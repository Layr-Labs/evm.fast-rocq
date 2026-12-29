From Candidate Require Import ProofBatch0014 ProofBatch0005 ProofBatch0000 ProofBatch0009 ProofBatch0006 ProofBatch0015 ProofBatch0030 ProofBatch0043 ProofBatch0022 ProofBatch0011 ProofBatch0004 ProofBatch0054 ProofBatch0047 ProofBatch0016 ProofBatch0023 ProofBatch0003 ProofBatch0036 ProofBatch0057 ProofBatch0001 ProofBatch0020 ProofBatch0063 ProofBatch0071 ProofBatch0038 ProofBatch0035 ProofBatch0018 ProofBatch0039 ProofBatch0052 ProofBatch0034 ProofBatch0072 ProofBatch0026 ProofBatch0007 ProofBatch0059 ProofBatch0019 ProofBatch0055 ProofBatch0013 ProofBatch0056 ProofBatch0027 ProofBatch0024 ProofBatch0037 ProofBatch0058 ProofBatch0042 ProofBatch0012 ProofBatch0045 ProofBatch0010 ProofBatch0033 ProofBatch0044 ProofBatch0068 ProofBatch0046 ProofBatch0053 ProofBatch0025 ProofBatch0049 ProofBatch0031 ProofBatch0028 ProofBatch0041 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0061 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0060 ProofBatch0067 ProofBatch0074 ProofBatch0077 ProofBatch0076 ProofBatch0064 ProofBatch0075 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qbzh.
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
Import QaC Qf2 QaQ Qbj Qa1 Qca Qcy Qa5 Qdu QaK Qox QBO QbE QiT.
Local Opaque Yi guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,Yl y=Yl x ->J x ->J y.
 


 


End RollbackDriver.

Lemma YaU2:driver=Dec(strlit "go")One(Const(n2w 1))(Seq Ycc(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YfT2 {F}(u:state 64 F)w:eval u Yap=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->Yal Yap u=true.
Proof.
intros G N C;unfold Yal;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
 
Theorem YfR7 {F}(s:state 64 F)p a:reached driver s p a ->
(p=driver /\a=s) \/(p=Seq Ycc(Return(Const(n2w 0))) /\a=YcY s) \/p=Return(Const(n2w 0)) \/
(p=Ycc /\driver_prefix s a) \/
exists x,driver_prefix s x /\Yal Yap x=true /\reached YU(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> & Px)|(x & Px & On & Rx)]]]].
+ rewrite YaU2 in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _ |-_=>cbn in H;injection H as <- end.
right;left;split;reflexivity.
+ inversion C;subst.
* right;right;right;left;split;[reflexivity|constructor].
* right;right;left;reflexivity.
+ inversion C.
+ change(child_run(While Yap YU)a0 q u)in C;inversion C;subst.
* right;right;right;right;exists a0;split;[exact Px|split;[eapply YfT2;eassumption|apply reached_root]].
* right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue |-_=>destruct O as[E0|E0];subst end;
[|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(YamX _ _ _ H)end].
eapply prefix_next;[exact Px|eapply YfT2;eassumption|eassumption].
+ right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qbzh.

Module QbfZ.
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
Import QaY Qa1 QLA Qh8 QIh Qep QiR Qoc Qbzh.
Local Opaque Yi guestAst evaluate.
 
Theorem YiKG {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,reached Ybv mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
(Ya fin(strlit "go")(n2w 0) \/
(eval ep Yky=Some(ValWord(n2w 0)) /\reached Ybv mid YfB ep /\evaluate(YfB,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If Yy9 YG5 panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya3 _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached Ybv mid YG5 mid).
{ change(reached(If Yy9 YG5 panLang.Skip)mid YG5 mid).
eapply reached_child;[apply reached_root|exact(branch_run Yy9 YG5 panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq epilogue_call YXe)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybv mid YXe ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YXe in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep Yky)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(Yatr ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run Yky YoH YfB ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End QbfZ.

Module QbSG.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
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
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 Q6D QbGl QbfZ Qbzh QaWO Qa1 Qdu QaK QaQ QbE Qbj Qa5 Qh8 Qep.
Local Opaque Yi guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YR bs pl rows n bo arr tx log builder fence first log YH.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 


 


End DriverRollback.
End QbSG.

Module Qb2P.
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
Import Qh9 Q68.
Import Qap QTx Qh8.
Definition YerC {F}(s:state 64 F):=exists ev rec,Ybd s /\YD s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
End Qb2P.

Module Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qm9 Qes Qfn QaR QbM Qad QZ QaMQ QaGv QaJH QaGt QaCC Qak6 QAE QdH QaE Qai Qap Qa2 ProtectedGlobal Qah Qfo QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Definition Yxv:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)Yxv=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YgnN {F}(start h t:state 64 F)lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YbA h msg ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA t msg) /\
forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(Ybhe start h t lower child msg rv Yxv registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(proj1 Heat)as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & _ & MsgEnd & End & _).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(YHT h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
(path_mapped _ _ _ _ M At)Heat Ix Region Ptr Top Al(conj(N.le_refl _)High) (fun k I=>Keys k(or_intror I))Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qov.

Module QOC.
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
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Q68.
Import Qd6 QcEX.
Import Qov QAC QGr Qgb.
Definition YatE {F}(s t:state 64 F) :=
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).



Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))Yxv=true.
Proof. vm_compute;reflexivity. Qed.





Theorem Yklq {F}(s t:state 64 F)ev base sp cap fp top r:
mapped s ->YG ev ->YD s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->

evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->YatE s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ split.
* intros k In;exact(globals_check_sound k _(Yvk k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
* intros a Before;apply(YWG s t ev base cap sp rv M Fr Ev Base Sp Cap Room(proj2 Limit)ltac:(lia)Width Run a).
-- left;lia.
-- exact(Ypy ev 16 a Fr ltac:(lia)ltac:(lia)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* pose proof(Yczw s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _(Yvk k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QOC.

Module QPa.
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
Open Scope N_scope.
Definition YajA:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition YaBf(p:prog 64):bool:=match p with
|panLang.Store e _=>match Yi5 e with Some _=>true|None=>false end
|_=>false end.
Local Example helpers_checked:forallb(fun f=>
Yeu f && Yme f && ev_stores_fit(params f)(Ym9 f) &&
checked_frame_control YaBf(arithmetic_reader 5)(Ym9 f) &&
forallb(fun k=>globals_check k(routine_keeps_global k 3)(Ym9 f))Yxv)YajA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YfYi {F}(x z:state 64 F)f args body ls rt r ev:
Ydv YajA f=true ->mapped x ->YD x ev ->YG ev ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->YatE(set_locals ls(dec_clock x))z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Fits) & Checked) & Keys).
pose proof(YCH x f args body ls rt(proj1 M)Enter)as Name;rewrite <-Name in Fits,Checked,Keys.
destruct(YcG x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros k InK;exact(globals_check_sound k _(Yvk k 3)body(proj1(forallb_forall _ _)Keys k InK)en z _(proj1 M)Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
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
rewrite(YafR u e k ev dst Off(eq_trans G Ev)Dst).
apply(Ybe1 ev a(w2n k)(flatten val)Record).
* rewrite <-LENGTH_length;exact(YdDH body en u(params f)e e0 k val Fits(QtW.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val).
* left;destruct Record;lia.
Qed.

Definition YaA7 f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem YiLt {F}(x z:state 64 F)f args body ls rt r:
YaA7 f=true ->mapped x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YatE(set_locals ls(dec_clock x))z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,Yb8J f key /\~List.In key Yxv /\Yeu f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(YcG x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(Yc5e key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G & W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End QPa.

Module Q8U.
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
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QhH Q68 Qbo Qa1P.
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
Import Qh9 Q68.
Import QOC Qov QEJ Q4M QcU QaR.
Lemma YcPL {F}(s t:state 64 F)child rec err ret:
mapped s ->Ybd s ->YD s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return ret),t) ->YatE s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(Ynl s t child rec err ret YqA handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
split;[intros k In;apply Keys;cbn in *;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom & Top & _);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.



Lemma Ya9f {F}(p:prog 64)(s t:state 64 F)r
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop) (watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YatE s t ->evaluate(p,s)=(r,t) ->
Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(Keys & Words)Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_ & _ & Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Q8U.

Module QZe.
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
Open Scope N_scope.
Import QbF QPa Qd6 QfF Q8U Qb2P QpD Qbw Qaf.
Inductive finish_action:=finish_free |finish_local |finish_stack |finish_copy |finish_exception |finish_other.
Definition Yy4 f:=
if YaA7 f then finish_free else if Ydv YajA f then finish_local
else if bool_decide(f=strlit "stack_push")then finish_stack else if bool_decide(f=strlit "memcpy")then finish_copy
else if bool_decide(f=strlit "frame_exception")then finish_exception else finish_other.
Definition Ydvi {F}(x:state 64 F)args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\scratchStart<=w2n d.
Definition Yetx {F}(x:state 64 F):=exists ev rec,YD x ev /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Lemma YiKV {F}(x:state 64 F):Ybd x ->Yetx x ->YerC x.
Proof. intros E(ev & rec & Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition YM2 {F}(x:state 64 F)f args:=match Yy4 f with
|finish_free=>True
|finish_local=>exists ev,YD x ev /\YG ev
|finish_stack=>exists ev,YD x ev /\YG ev /\YbBo x ev
|finish_copy=>Ydvi x args
|finish_exception=>Yetx x
|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_memcpy))Yxv=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yb2g {F}(x z:state 64 F)f args body ls rt r:
mapped x ->Ybd x ->QJ.entry_call x f args body ls rt ->YM2 x f args ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YatE(set_locals ls(dec_clock x))z.
Proof.
intros M Empty Enter;unfold YM2,Yy4;destruct(YaA7 f)eqn:Rel.
{ intros _;exact(YiLt x z f args body ls rt r Rel M Enter). }
destruct(Ydv YajA f)eqn:Helper.
{ intros(ev & Ev & Fr);exact(YfYi x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev & Ev & Fr & base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hi & Lo & Floor & Order).
destruct(YB4 x args body ls rt(proj1 M)Enter)as(-> & Width).
exact(Yklq(set_locals ls(dec_clock x))z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
assert(Same:body=Yh guestFn_memcpy).
{ unfold lookup_code in Look;rewrite YaCq in Look;destruct(_ && _)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _(Yvk k 6)_(proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x))z r(proj1 M)Run).
- intros a Low;assert(Avoid:YaaK x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N & Bound & D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(YgH _(set_locals ls(dec_clock x))a(proj1 M)(YaPp x args _ ls rt a(proj1 M)Enter Avoid)
(Yh guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev & rec & Ev & Cur & Fr & Low & Gap)Run Flow.
assert(Quiet:Yeu(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(YcG x z _ args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D Look)as(err & _ & Arg & ->).
exact(YcPL(set_locals ls(dec_clock x))z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End QZe.

Module QP1.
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
Open Scope N_scope.
Import QbF QPa Qd6 QfF Q8U Qb2P Qbw Qaf.

Import QU Qatr Qabd QpD QZe QaV.
Local Opaque evaluate Yi guestAst.
Definition Ycm0 {F}(x:state 64 F)args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.

Lemma Ydvh {F}(x z:state 64 F)args body ls rt r:
mapped x ->QJ.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycm0 x args ->Ydvi x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(YcG x z(strlit "memcpy")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Run Good)as(v & ->).
destruct En as(vs & Args & Look & _).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),YaCq in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:Ya en(strlit "dst")d)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycsu en z d n v M D Nn Run)as Len.
assert(Fit:YUm d<dimword 64)by(unfold YUm;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(Ybpv en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.

Lemma Yh19 f:Yy4 f=finish_copy ->f=strlit "memcpy".
Proof.
unfold Yy4;destruct(YaA7 f);[discriminate|];destruct(Ydv YajA f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End QP1.

Module Qqw.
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


Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,Yx y=Yx x ->P x ->P y.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->Yha root start P p f args.
Theorem Yawx p:YeM leaf callee p=true ->ProofBatch0063.Qis.YvX root start P p.
Proof.
induction p;cbn[YeM];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|]end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply ProofBatch0063.Qis.YgGe;[exact same|exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|]end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply ProofBatch0063.Qis.YgGd;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply ProofBatch0063.Qis.YgGc;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.

End Lexical.

Theorem YEG {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow:
mapped start ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qis.YvX root start P q) ->
(forall q f xs,allow f=true ->YJ q f xs ->Yha root start P q f xs) ->
YeM leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaU r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.Qis.YvX root start Lift root).
{ refine(Yawx root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YP q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At(Get x Mx B Live)E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(Yac _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At(Get x Mx B Live)En E Flow). }
intros r t Init E Flow.
exact(Get t(YP _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))
(Plan start r t(lr0 _ _) (Pack start M eq_refl Init)E Flow)).
Qed.

Lemma Yqt {F} root(start:state 64 F)p u q v:
lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End Qqw.

Module Q8J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql5 Qak Qab Qao QN QT QeL QOL Q69 Qh8 Qbv Qd1 Qbe Qag Qac QaV Qbr Qaa QG QQ QJ.
Open Scope N_scope.
Import QMn Qis Qqw Qa3 Qbg Qab Qaa Qaf.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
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
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->Yha root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p) ->
YeM leaf(YDL finish_allow)q=true ->ProofBatch0063.Qis.YvX root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
refine(YEG q s P leaf(YDL finish_allow)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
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
Theorem YcV6:ProofBatch0063.Qis.YvX root start P(Yh guestFn_finish_child).
Proof.
refine(checked_finish_phrase(Ycm2 YaRh)_ _ return_finish_checked).
intros p Test;destruct(YetL YaRh p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YaRh h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YaoS]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Q8J.

Module Q9e.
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

Definition Ygd3:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Ym9 f))Ygd3.
Local Example nonjournal_finish:forallb(fun f=>match Yy4 f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Q8J Qis Qa3 Qbi.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Q9e.

Module Q6E.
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
Lemma Ycsn {F}(call z:state 64 F)child rv:
mapped call ->Ya call(strlit "child")child ->
YHl(memory call)child 168 264 ->YHl(memory call)child 176 272 ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->YatE call z.
Proof.
intros M Child Ac St Run;destruct(YddJ call z child rv M Child Ac St Run)as(_ & Words).
split;[|intros;apply Words]. intros k Member.
refine(YbD k _(Ybw k 12) (Yh guestFn_rollback_child_access)_ call z _(proj1 M)Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Q6E.

Module Qbrl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaX Qak QY QoZ Qkr Qav Qhz Qa0 Qdr QaJ QaF QQ QmE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Lemma YfTk {F}(s t:state 64 F)src rv:
Ya s(strlit "src")src ->Yj s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s /\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(YsV s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply YoG in Run;subst last;split;reflexivity.
Qed.
Lemma YiAK {F}(s t:state 64 F)ev child src rv:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(Ywg,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
pose proof(Ya0E _ _ _ _ _ _(Ydy s _ ev 96 Ev)Store)as Keep.
destruct(Ybi _ _ _ _ Store)as(L & Gl).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
assert(S:Yj u child 136=panSem.Word src)by(unfold Yj;rewrite Keep by exact Apart;exact Src).
assert(N:Yj u src 24=panSem.Word(n2w 0))by(unfold Yj;rewrite Keep by exact Header;exact Count).
destruct(Yp5 _ _ _ _ _ _ Tail)as(args & b & ls & sh & out & z & Args & Look & Call & End).
change(extra.OPT_MMAP(eval u)[Yf3 136;Ykx 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(Yf3 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(Ykx 136))as[srcv|]eqn:R;[|discriminate].
injection Args as <-;pose proof(YsV u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:Ya entry(strlit "src")src)by(unfold Ya;reflexivity);
pose proof(YfTk entry z src out B N Call)as[Same Keys]end.
apply YoG in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem YiAb {F}(s t:state 64 F)ev child logs src rv:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->
Yj s child 88=panSem.Word logs ->Yj s logs 8=panSem.Word(n2w 0) ->
Yj s child 136=panSem.Word src ->Yj s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(YSV,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl & last & Read & Body & ->).
pose proof(YsV s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & z & N & B & ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in *.
assert(Cl:Ya one(strlit "cl")logs)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsV one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr & v & P & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & w & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry YbgX=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq Yrt Ywg,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[Yrt evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:Ya entry(strlit "child")child)by(unfold entry,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(YiAK entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qbrl.

Module QchV.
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

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import QbF Qap Qdr QaP Qag Qcv ProtectedGlobal QaL Qgk QKb QcE.
Definition YdQM {F}(p tail:prog 64):=forall(s t:state 64 F)parent child ret,
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=Yi /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\Ya u(strlit "child")child /\
globals t=globals last /\ globals u=globals s /\ (forall a,YzZ parent a ->memory u a=memory s a).
Lemma YhxZ {F} i op q tail:List.In i[64;72;184;192] ->@YdQM F q tail ->
@YdQM F(Seq(Ydg3 i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Rest).
destruct(Ybi _ _ _ _ Put)as(L & G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
destruct(Next u t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu K Room Rest)
as(z & last & T & Mem & Cz & Ez & Chz & Gz & Gs & Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Yxb _ _ _ _ V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ydy s _ parent i Ev)V Put)as(_ & _ & Other).
apply Other,Sep,I.
Qed.
Lemma YkBF {F} tail:@YdQM F(YbxA tail)tail.
Proof.
do 3(apply YhxZ;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma YkBC {F} tail:@YdQM F(YbjJ tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & _ & Body & ->).
set(entry:=set_var Y6r v s)in *.
set(test:=If(Cmp Lower(Yf3 192)YaJ7)(Assign Local Y6r(Yf3 192))panLang.Skip).
change(evaluate(Seq test(YbxA tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(Yih test eq_refl entry _ _ Test). }
pose proof(Yf6 _(@YgZ F)test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG : globals u=globals entry);exact Ev).
assert(ChU:Ya u(strlit "child")child).
{ unfold Ya;rewrite(Ybl(strlit "child")test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(YkBF tail u last parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Test)C)Eu ChU Room Body)
as(z & fin & End & Mlast & Cz & Ez & K & Gz & Gs & Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End QchV.

Module Q9y.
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

Import QY.

Import QcZ Qbh QgS QaF.
Import QbRA QbRB QJ Qaa.
Import Qap QZ Qdr QaL Qbjo QKb.
Import Qbrl QchV.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YzZ parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
Yh8(cells(Ybeg child field handle count))(fun a=>~YzZ parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yq by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yq by lia;lia.
Qed.
Theorem Ydtm {F}(s t:state 64 F)parent child logs tab ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(Ybeg child 88 logs 8)(memory s) ->holds(Ybeg child 136 tab 24)(memory s) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ (forall a,YzZ parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(YeI7 _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YcLh _ _ _ _ _ G Kid Sep Merge)as(Gl & _ & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(YcsB _ _ _ _ 192 Parent Ch Add)as(ps & cs & _ & _ & _ & Other).
destruct(Ybi _ _ _ _ Add)as(Lw & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:Ya w(strlit "child")child)by(unfold Ya;rewrite Lw;exact Ch).
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First)Code).
destruct(YkBC YSV w t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Add)Cmid)Ew Kw Room Repay)
as(u & last & Finish & End & Cu & Eu & Ku & LastG & EntryG & Keep).
assert(Prefix:forall a,YzZ parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:Yva(fun a=>~YzZ parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(YzZ parent a));tauto. }
destruct(Y1c _ _ _ _ W(collection_below_parent child 88 logs 8 parent ltac:(lia)ltac:(lia)Gap Room)Logs)as(_ & Ptr & Len).
destruct(Y1c _ _ _ _ W(collection_below_parent child 136 tab 24 parent ltac:(lia)ltac:(lia)Gap Room)Table)as(_ & Src & Count).
destruct(YiAb u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Q9y.

Module QOv.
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
Import Q9y QKb QgR QaE Qap Qbjo QaL QZ QY.
Definition Yajv {F}(call:state 64 F)(parent:word 64):=
exists child,Ya call(strlit "child")child /\w2n child+280<=w2n parent /\
exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(Ybeg child 88 logs 8)(memory call) /\holds(Ybeg child 136 tab 24)(memory call).
Lemma YbYl {F}(call z:state 64 F)parent rv:
mapped call ->YD call parent ->YG parent ->Yajv call parent ->
evaluate(Yh guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->YatE call z /\Yj z parent 216=Yj call parent 216.
Proof.
intros M Parent Fr(child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table)Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(Ydtm call z parent child logs tab rv(proj1 M)Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G & W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in *;lia);cbn in *;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(Ypy parent i a Fr);[cbn in I;lia|lia].
- apply(Ypy parent 96 a Fr);lia.
Qed.
End QOv.

Module QlO.
Import Base.
Import words.
Import panSem.
Import Qap QZ Qel.
Open Scope N_scope.
Import Qa7.
Definition YaaX(child a:word 64):=exists i,List.In i[8;16;232] /\a=(child+n2w i)%w.
Lemma Yaoa child rec a:YG child ->w2n rec+104<=w2n child ->
YaaX child a ->Yen child rec a /\w2n child<=w2n a.
Proof.
intros(_ & Fit & _)Gap(i & I & ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(Ydg child i j ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq || reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QlO.

Module QbGm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcg QhO QpJ QaE0 QamW QaOC Qa4 Qar Qaad Qazi QaI Qea Qd0 Qgn QY Qac QbD Qlw QaD7 Qdp Qaq Qfp QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qavk QaO9 Qajq QaG QAH Qe0.

Lemma YgXx {F}(s t:state 64 F)hp item index key value:
let r:=table_arrays_at item in let tab:=Yv item in
Ybb s hp item ->Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
evaluate(Yh guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,Yaj s tab 24 count /\w2n index<w2n count /\
memory s(Ye8(array_order r)index)=Word leaf /\
key=(array_keys r+leaf*n2w(Qar.table_stride item))%w /\
memory s(YbJ(array_nodes r)leaf(n2w 8))=Word value /\
Yb5(Yas item)(YV item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(Ybgk _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(YhbZ _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(YbIi s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qar.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End QbGm.

Module QDZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QhO QpJ Qar Qa4 QaI Qd0 Qea Qdp Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import QaPS QbGm Qajq QaG Qavk Qlw.
Import QbW.
Import Qafv.
Import Qae Qad QUC Qab Qaq QanY Qalt QnP QnS Qagu.
Import Qage Qbb QdL QaR QaT Qa9 QaA.
Definition Yje {F}(en:state 64 F)bs tx msg owns(X:word 64->N->Prop):=
forall hp old fresh warm,Yo en hp ->List.Forall2(YaP en bs)(block_rows++[YaC])old ->
List.Forall2(YaP en tx)tx_rows fresh ->List.Forall2(YaP en msg)message_access_rows warm ->
YcS en hp owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->
exists b n,X b n /\YA b n a.
End QDZ.

Module Qasx.
Import QaA.
Import QmF.
Import Base Classical.
Import words.
Import panSem.
Import QaG Qbf QaR QaT Qad Qa9 Qbm QbW Qar QaI QU QbI Qaq Qcb Qbn QDZ QdL QOr QcV Qcq Qbb QdR.
Open Scope N_scope.
Definition Yfpn {F}(en:state 64 F)bs tx msg owns(P:list table_instance->Prop):=
forall hp old fresh warm,Yo en hp ->
List.Forall2(YaP en bs)(block_rows++[YaC])old ->
List.Forall2(YaP en tx)tx_rows fresh ->
List.Forall2(YaP en msg)message_access_rows warm ->
YcS en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem Ye3W {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:
YZ s bs tx msg fence first owns ->Yo s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yfpn s bs tx msg owns X ->
(forall os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->List.Forall2(YaP s msg)message_access_rows ws ->
YcS s hp owns((os++fs)++ws) ->
forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yfpn t bs tx msg owns X.
Proof.
intros(h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)H Grow Dom Byte Cov Frame.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:YcS t stop owns((old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaP t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(Yg8 t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(Yg8 t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(Yg8 t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem Yb24 {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:
YZ s bs tx msg fence first owns ->Yo s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->Yje s bs tx msg owns X ->
(forall os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->List.Forall2(YaP s msg)message_access_rows ws ->
YcS s hp owns((os++fs)++ws) ->
forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yje t bs tx msg owns X.
Proof.
apply(Ye3W s t bs tx msg fence first hp stop owns
(fun group=>forall a,YhQ bs tx msg group a ->exists b n,X b n /\YA b n a)).
Qed.
End Qasx.

Module Q9Q.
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
Import Qn9 QahF QbfM QUq QtW Qh7 QbD Qd7 QbF QgR QeV.
Import alignment.
Import QchP QhX QmF QOr QdL Qbf QaG QbW Qa4 Qh5 Q7k Qar Qeb Qd2 QbM QWV QdG QlH Qaq Q9b QeU Qae QdJ.
Import Qasx Qa9 Qbm Qbb QaT.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Ya8F(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst /\(forall hp,Yo s hp ->w2n dst+size<=w2n hp) /\
Ye3E s bs tx msg owns dst size /\
YdSI s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem YkSm(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YD s ev ->YG ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Ya8F s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(Yj t ev 144=Yj s ev 144 /\Yj t ev 216=Yj s ev 216 /\Ya8F t dst(w2n cap)) /\(Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits(After & Bounds & Separated & Catalog)Run(Tables & Original).
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ya8L s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaQ YI(Yh guestFn_set_retdata)s)as(k & Work).
destruct(Ye2h s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)
as(_ & Keys & _ & Keep).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Ypy ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(YyX s bs tx msg fence first hp owns Tables Ptr)as(old & fresh & warm & Block & Tx & Warm & Gr & Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((os++fs)++warm) ->
forall a,YhQ bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a[B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold YA in *;try lia;try(left;lia).
+ destruct(proj1(proj1 G0 r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
+ pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold YS in Far;destruct Far;[right|left];lia. }
assert(C:YdSI t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(YfqO s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top(N.le_refl _)Tables Separated ltac:(lia)_(Keys _)(Keys _)Dom Byte Outside).
intros h parts records zones idx D Name Ready(Saved & Written & IX)Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i).
{ pose proof Fr as(Floor & Roof & _);change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?Yq in * by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+ intros h H;unfold Yo in Top,H;rewrite Top in H;injection H as <-;exact Fit.
+ split;[|exact C].
exact(Ye3W s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YS dst(w2n cap)b len)
Tables Ptr(N.le_refl _)Dom Byte Separated KeepLookup).
- split;[split|].
+ apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+ destruct C as(h & parts & records & zones & o & f & ix & End & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+ intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem YkSn(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YD s ev ->YG ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Ya8F s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(YkSm s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Q9Q.

Module QcFg.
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
Import Qn9 QahF QbfM QUq QtW Qh7 QbD Qd7 QbF QgR QeV.
Import alignment.
Import QchP QhX QmF QOr QdL QaG QbW Qa4 Qh5 Q7k Qar Qeb Qd2 QbM QWV QdG QlH Qaq Q9b QeU Qae QdJ.
Import Q9Q Qasx QDZ Qjj QiI QgC QanY Qbx Qcb Qc4 Qbf.

Theorem YiSl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Ya8F bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M(Tables & Catalog)Owned[H Top Al Grow BG TG Dom Byte Older]End Accounts Index.
pose proof Tables as(h & os & fs & ws0 & Ptr & A & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold Yo in Top,Hh;rewrite Top in Hh;injection Hh as <-;exact End.
- split.
+ refine(Ye3W s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YS hp size b len)
Tables H(proj1 Grow)Dom Byte _ _).
* intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
right;exact(proj2(proj2(Ycu s hp _ _ _ _ Live Base Wide b len Seg))).
* intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r & b & len & I & Seg & C)]]];unfold YA in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & Limit);lia.
+ pose proof Catalog as(h & parts0 & records0 & zones0 & o & f & ix & Hh & D0 & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
assert(Rt:Yay t top ix).
{ refine(Yanz s t hp top ix Ready(proj1 Grow)Dom Byte _).
intros b len a Seg In;apply Older;pose proof(Yc1 s hp ix b len Ready Seg);unfold YA in *;lia. }
refine(Yddf s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as <-.
assert(Pieces:forall b n0,Yea s hp dir parts records zones b n0 ->forall a,YA b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(YmL s hp dir parts records zones Dir b n0 Piece);unfold YA in *;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply Y0Z|split]].
* exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Top(proj1 Grow)(or_introl eq_refl)Accounts Pieces).
* split.
-- intros b n0 a((q & length & Known & Lower & Upper) & Far)In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir)))q length Known);unfold YA in *;lia.
-- split;[exact Registered|split].
++ intros b len Piece;left;exact(proj2(proj2(YmL s hp dir parts records zones Dir b len
(YvN s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++ intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(Ya6 t top top r ix(YaO _ _ _ R)(YaO _ _ _ Rt));congruence).
subst r;left;exact(proj2(Yc1 s hp ix b len Ready Seg)).
Qed.
End QcFg.

Module Q9z.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QaB QBY.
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
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Qv2 QNA Qbeq QaL Q4V Qgn QoZ QWX QbA Qah Qav Qln QQ Qj8 QaD.
Local Opaque Yi guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:YxR):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:Yh guestFn_rollback_child_access=Seq(YT1 168 264)(Seq(YT1 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition Yd6R f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qah.entry_ok k Yd6R)(functions guestAst) &&
Qah.keeps_key k Yd6R(Yh guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
 


Import Qbnc Qx2 Qu7 QdL.


 
End Q9z.

Module Qaay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9e Qv2 QIp QaD Qas Qap QOC Qov QaE QQ Qah Qa2 QAo Q6E QOv Q9y Qn9 QbF QgR Qc5 QT QN Qln QaV QaK Qj8 QaA QU QaL QdO QbK QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qak QG QahF QbfM QUq Qbo Qad Qae QcFg Qac.

Import QNA Qbnc Q9z Q7k Qay QaH.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Qaay.

Module Qaaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9e Qv2 QIp QaD Qas Qap QOC Qov QaE QQ Qah Qa2 QAo Q6E QOv Q9y Qn9 QbF QgR Qc5 QT QN Qln QaV QaK Qj8 QaA QU QaL QdO QbK QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.









End Footprints.
End Qaaz.

Module QaaA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9e Qv2 QIp QaD Qas Qap QOC Qov QaE QQ Qah Qa2 QAo Q6E QOv Q9y Qn9 QbF QgR Qc5 QT QN Qln QaV QaK Qj8 QaA QU QaL QdO QbK QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qak QG QahF QbfM QUq Qbo Qad Qae QcFg Qac.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.



End Footprints.
End QaaA.

Module Qb9w.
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
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| matched_access_case child rv:Ya s(strlit "child")child ->
YHl(memory s)child 168 264 ->YHl(memory s)child 176 272 ->
handled_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv))
| empty_merge_case ev rv:YD s ev ->YG ev ->Yajv s ev ->
handled_child_return s(Yh guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
| clear_retdata_case ev rv:YD s ev ->YG ev ->Ya s(strlit "n")(n2w 0) ->
handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv))
| grow_retdata_case ev len cap rv:YD s ev ->YG ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qa3.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint(s:state 64 F):=Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
| reuse_retdata_case ev len cap dst rv:YD s ev ->YG ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv))
| truncate_child_case child rv:Ya s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=Y8(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
Yh8(footprint s)(YarG tab nodes order cap)) ->
(forall u,evaluate(YT1 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=Y8(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\Yh8(footprint s)(YarG tab nodes order cap)) ->
placed_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qb9w.

Module QbN3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qv2 QQm QbGl Q69 Qh8 Qep Qc5 Qbr Qaa Qac QQ QT QN QJ Qbv Qao Qaf QaA Qas QaD QbfZ QaWO Q6D Qb2P Qb9w Q9e QZe QbK QbF Qa1 Qab QU QY Qdu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End QbN3.

Module Qa1R.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Definition Yato {F}(s:state 64 F):Prop:=exists op ev rec,
eval s Yan=Some(ValWord op) /\YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\Ya0 s ev rec /\
((exists fuel,YvU YcE fuel op=true) \/95<=w2n op<=127).
Import QbN3 QbF QbK.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YR bs pl rows n bo arr tx log builder fence first log YH.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.


End DriverRollback.
End Qa1R.

Module QyC.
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
Import QaY Qa1 QLA Qh8 QIh Qep QiR Qoc Qbzh.
Local Opaque Yi guestAst evaluate.
 

Import QbfZ.

 
Theorem YafT {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,reached Ybv mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
((Ya fin(strlit "go")(n2w 0) /\evaluate(YoH,ep)=(None,fin)) \/
(eval ep Yky=Some(ValWord(n2w 0)) /\reached Ybv mid YfB ep /\evaluate(YfB,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If Yy9 YG5 panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya3 _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached Ybv mid YG5 mid).
{ change(reached(If Yy9 YG5 panLang.Skip)mid YG5 mid).
eapply reached_child;[apply reached_root|exact(branch_run Yy9 YG5 panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq epilogue_call YXe)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybv mid YXe ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YXe in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep Yky)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(Yatr ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run Yky YoH YfB ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End QyC.

Module QbXw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qv2 QQm QbGl Q69 Qh8 Qep Qc5 Qbr Qaa Qac QQ QT QN QJ Qbv Qao Qaf QaA Qas QaD QbfZ QaWO Q6D Qb2P Qb9w Q9e QZe QbK QbF Qa1 Qab QU QY Qdu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbN3 QyC QbfZ.
Import Qoc.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

 



End ChildArmRoot.
End QbXw.

Module QcFh.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)Y01)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbrd QXb ProtectedGlobal.
Import QaS5 QbCW QuV QaKA.

 
Theorem YfZv {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjE s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(Yet9 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=YaY s op).
intros z r Exec Good.
pose proof(YgtR en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold YvU in Static;destruct(YfR op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Exec.
assert(Flow:YaU r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction).
destruct(Ysx p en z ev rec fuel r Static M Fr(YhF s en ev rec eq_refl Stack)Exec Flow)
as(S & K & W);split;[|exact S].
apply(YbG0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r(YXC s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem YfZu {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjE s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
apply(Yet9 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=YaY s(n2w b)).
intros z r Exec Good.
destruct(YgID b en z ev rec hp r Range eq_refl M Fr
(YhF s en ev rec eq_refl Stack)H Max Exec Good)as(S & Keys & Words).
split;[|exact S].
pose proof(YasF b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(YfR _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(YbD key(preserves_key key 8)(Ybw key 8)
(QXb.push_leaf b)_ en z r(proj1 M)Exec).
cbn[QXb.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(YaVw s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End QcFh.

Module Qb9x.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YR bs pl rows n bo arr tx log builder fence first log YH.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

 


End DriverRollbackReturn.
End Qb9x.

Module FlooredDriverReturn.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.

Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.
Import QaS5 QbCW QuV QaKA.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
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

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ QQO Qbre QFG QCH QBQ QBf Qr3 Qep.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW Qaq QrK QZ Qbo.
Import Qv2.
Import QIp Q6D Qaoq.
Import QuV QaKA QcFh Qb9x QyC.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YR bs pl rows n bo arr tx log builder fence first log YH.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

 
Theorem YiOg root(start a b:state 64 F):
mapped start ->reached root start Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached Ybv a YfB ep ->
P ep ->evaluate(YfB,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep /\P ep /\evaluate(YoH,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(YafT a b Done Run)as(ep & _ & Epi & Br).
pose proof(Yere a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop & RootRun)|(_ & ArmSite & Arm)];[left;exists ep;exact(conj(YP _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

 
Theorem YiOf(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s Yz a ->evaluate(Yz,a)=(None,b) ->
~Yato a ->P a ->P b) ->
(forall a ep fin,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfB ep ->P ep ->evaluate(YfB,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl y=Yl fin).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)
by(intros x y E;exact(YXC x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,Yl y=Yl x ->G x ->G y).
{ intros x y E[Px|(ep & fin & Me & Pe & Rr & Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(YfRX P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(Ya5x driver s x y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(YiOg driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep & Me & Pe & Rr)|Pf].
+ split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)(Yatr ep fin Rr))as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=Ybj(Ya2 x)pc)in *.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(Yato a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
+ exact(YfZv a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body).
+ rewrite <-(n2w_w2n op)in Fetch.
exact(YfZu a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec(w2n op)lo
Before After La Range Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module QbN4.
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
Import Classical.
Open Scope N_scope.
Import Qag Qac QT QN Qa4 QcX Qar QaI Qaq QZ Qah Qax Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qb1 QbF QeG Qwg QQ Qab Qav QKj Qaj Qcl QaQ Qap QY Qad QG QJ Qaa.
Import Qakd Qad4 Qv2 Qbo QsJ QaG Qae QaD.
Local Opaque Yi guestAst evaluate.
 
Definition YaRX(key:mlstring):bool:=
forallb(Qah.entry_ok key Ybet)(functions guestAst) &&Qah.keeps_key key Ybet Ymd.
Example start_key_checks:YaRX journal_key=true /\YaRX(strlit "journal")=true /\
YaRX(strlit "journal_cap")=true /\YaRX(strlit "bs")=true /\YaRX(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yknc {F}(s t:state 64 F)child rec ret key:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdJ child ->YjC s child ->YaRX key=true ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold YaRX in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(YadW s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall k,Qah.keeps_key k Ybet Ymd=true ->forallb(Qah.entry_ok k Ybet)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(Yao _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb & Cb).
destruct(YIT before last rec ret Cb Tail)as(Gl & _).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem YaWD {F}(x y:state 64 F)child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdJ child ->Ybd x ->YjC x child ->
YaRX key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),YeuT in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(Yknc en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End QbN4.

Module QbN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii Qbb QaO Qbn Qas Qaz Qac Qav QQ QG QN QT QJ Qaf QY Qbm Qb5 QU QbT.
Import QC5 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.
Import Qa4 Qar Qad Qh6 QcP Qap QH5 Qae Qa9 QaT.
Import Qbph Qa20 QaNT Qbpi QbN2 Q7u QcFf Qa8k Qv2 QcD QaI QaD QsJ QZ Qaq QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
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
Import Classical.
Import Qag Qac QT QN Qa4 QcX Qar QaI Qaq QZ Qah Qax Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qb1 QbF QeG Qwg QQ Qab Qav QKj Qaj Qcl QaQ Qap QY Qad QG QJ Qaa.
Import Qakd Qad4 Qv2 Qbo QsJ QaG Qae QaD.
Local Opaque Yi guestAst evaluate.
Import Qa8k QOD QzN QBf QdL QbC Qj8 QCH QsJ.
Import QcFe QaMR Qcd QEF Qr3 Qu7 Qx2.
Import Qakd QkD QcB QdC.
Import QcX Qc5 QAA QhH Qm3 Qel QwQ QeG Qwg QKj.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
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
Import QaU Qaj QaN Qch Qs1 Qbi Qqj Qss QbK QbY Qda.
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
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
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
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR QnW.
Import QJc.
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
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import Qr5 Qh7 QmX Qj0 QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qbw Qdc.

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QNA Qbeq QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Import QafN Qb2H QbCO Qblp QmD QcX.
Import QaaO QbN4 QcFf Qad4 Qakd Qa8k.

 
Lemma YdVR {F}(x:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
YcR x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
YFl x tx log address ->
exists hp old fresh warm,Yax8 x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z & J & C) & AF & LF & _ & Slot & Leaf & Roots).
exact(YkTm x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia)Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp)end)).
Qed.

 
Lemma YggO {F}(x y head:state 64 F)child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdJ child ->Ybd x ->YjC x child ->
evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->
YFl x tx log address ->YFl head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj & Cl & Cc & _ & _).
pose proof(Yb2l x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm & _ & _ & Dom & _).
assert(Sy:YFl y tx log address).
{ apply(Ye5B x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(YaWD x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(YaWD x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(YaWD x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(Ye5B y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal(@globals 64 F)Fr)).
- exact(f_equal(@memaddrs 64 F)Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Fr)).
Qed.
End QbN5.

Module Qr2.
Import Qh8.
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
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QcO.
Import QuV QaaO FlooredDriverReturn QcFh Qa1R Qoc Qep QIh QaD Qaoq QbN5 Qa8k QcP Q4B Qas.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition YgG(x:state 64 F):=YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition YbCN(x:state 64 F):=YgG x \/
exists ep fin,mapped ep /\YgG ep /\evaluate(YoH,ep)=(None,fin) /\Yl x=Yl fin.

Lemma Yxi(x y:state 64 F):Yl y=Yl x ->YgG x ->YgG y.
Proof. exact(YXC x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma Yecn(x y:state 64 F):Yl y=Yl x ->YbCN x ->YbCN y.
Proof.
intros E[L|(ep & fin & M & P & Run & Same)];[left;exact(Yxi x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma YcIr(head:state 64 F)owns:
YaR head bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->YFl head tx log address ->YgG head.
Proof.
intros T Cover Low Seed.
pose proof(YzY head bs tx msg fence first owns _ Cover T)as Tables.
destruct(YdVR head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
exists nil;split;[|apply Yb6u].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma Yech(a out:state 64 F):
mapped a ->evaluate(Yz,a)=(None,out) ->YgG a ->
(~Yato a ->YgG out) ->YgG out.
Proof.
intros M Body La Other.
destruct(classic(Yato a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
- exact(YfZv a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite <-(n2w_w2n op)in Fetch.
exact(YfZu a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec(w2n op)lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End Qr2.

Module QdpA.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.

Import Qakg Qr2 QaKA QuV QBL Qa1R.
Theorem YhIi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->eval s Yan=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->
YZ s bs tx msg fence first owns ->Yce s ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~Yato s -> ~Yabi op ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo t) ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call(hp & os & fs & ws & H & A & Max & _) (ev & rec & Fr & Small & Gap & Stack)Live Other.
apply(Yech bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(Yabi op))as[Price|No];[|exact(Other Miss No)].
assert(Check:YQk(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(YQk(n2w(w2n op))=true);apply YcMG.
destruct Tail as[Swap|[Data|[([|] & E)|([|] & E)]]];unfold YED,YJL in *;lia. }
destruct(YEK s t ev rec hp op(or_introl Price)Fetch M Fr Small Gap Stack H Max Call)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
pose proof(YQp s t(w2w op)M Fetch Check Call)as J.
apply(YaVw s t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End QdpA.

Module QcXH.
Import QaE.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.

Import Qakg Qr2 QaKA QuV QBL Qa1R.

Import Qkf QbGk QQy QUY Qac3 QacE QQl Qak QdpA.

 
Lemma YjR6 f cost:
Yrh f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qakg.rollback_counter_keys=true.
Proof.
unfold Yrh;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem YhIm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->eval s Yan=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->
YZ s bs tx msg fence first owns ->Yce s ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~Yato s -> ~Yer s op ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo t) ->
YgG bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(YhIi s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(Yer s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev & rec & Fr & Low & Gap & St).
apply(Yet9 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
Before After s t(w2w op)ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other & Active & Short)].
- assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & message & flag & Static)].
- exact(YdRf(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YdaK(w2n op)(YaY s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)). }
split;[exact(Yxi bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(Ya0(Yl z)ev rec);now rewrite Same.
- unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=YaY s(w2w op))in *.
set(Q:=fun x:state 64 F=>YOH s x ev rec /\
forall k,List.In k Qakg.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(Yby6 ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good).
- intros x y E(C & K);split;[exact(Yaps s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y(C & K)Entry Body End;split.
+ exact(YbKQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ intros k In;destruct Entry as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybw k 7 f(proj1(forallb_forall _ _)(YjR6 f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x))y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack & Keys & Words) & Journal);split;[|exact Stack].
apply(YbG0 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
Before After en z dispatcher r(Yxi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live)Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End QcXH.

Module QaCh.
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
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QcO.
Import QbE.
Definition YbGS {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre /\Yal Yap pre=true /\Yl a=Yl(dec_clock pre) /\
clock b<=clock pre /\ clock a<=clock pre.

Theorem YkdA {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre /\Yal Yap pre=true /\x=dec_clock pre) ->reached driver s YU x ->evaluate(YU,x)=(None,y) ->
source_work YI YU x=Some j ->lower<=clock y ->Live x ->
Result y /\(Yal Yap y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaQ YI driver s)as(k & W).
destruct(YaDW s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s Ycc u ->Result u ->(Yal Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBe _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl)))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (YasN s));[exact(Rf s(YcY s)eq_refl R0)|intros _;exact(Lf s(YcY s)eq_refl L0)].
Qed.

 
Theorem Ylsi {F}(s t:state 64 F)rv lower(G P R:state 64 F->Prop):
let L:=fun u=>(G u /\Yce u) /\P u in
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall x y,Yl y=Yl x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) ->
(forall x,G x ->exists hp,Yo x hp /\w2n hp<=w2n Yy) ->
(forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yo x hp ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YbGS s a b ->L a ->(G b /\R b) /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
Yer a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t /\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y)
by(intros x y E(A & B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E((A & ev & rec & Fr & Low & Gap & Stack) & B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
apply(YkdA L(fun x=>G x /\R x)s t rv lower Lf EndFrame Start(conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j(pre & Prefix & On0 & ->)At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Ya5x driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time(ex_intro _ pre(conj Prefix(conj On0(conj Frame(conj(N.le_trans _ _ _ ClockBound(N.le_sub_l _ _))MidClock))))) (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+ intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(Yer a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga & ev & rec & Fr & Low & Gap & St) & _). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:Ya0 out ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YEK a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End QaCh.

Module Qblq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qep Qup QIh Qca QiR QLA Qh8 QqQ Qoq Qak Qoc QaY Qa1 QU QY QbhQ QcP Qbo QaA Qas QbM Qage Qsw Qad Qa2 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ycnv {F}(mid fin:state 64 F):
Ya mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid) ->
eval mid Yky=Some(ValWord(n2w 1)) ->evaluate(Ybv,mid)=(None,fin) ->
exists ep,Yl ep=Yl mid /\evaluate(YoH,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If Yy9 YG5 panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid Yy9=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya3 _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep Yky=Some(ValWord(n2w 1)))
by(change(eval(Yl ep)Yky=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YXe in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qblq.

Module QaOE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbo QzA QcP QaA Qage QrB QbX Qas QbM Qsw QQ.
Open Scope N_scope.

Import QbhQ QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs.

 

Theorem YeOe {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index IndexS.
split.
- exact(YGD s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Yba6 s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End QaOE.

Module Qa5q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QBv QbX Qem Qsw QaA QcP Qgr Qage Qar QcV Qcb Qbm Qb5 Qbn QaT Qa9 Qbb QaO Qas Qaz QY QU QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaLb QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE.

 

Theorem YgxI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=YR bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdC s hp owns(old++fresh))
by(eapply YahB;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yat owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Ypk s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct block.
- exact(Ya6V s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Ya6V s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(Yfjf s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qa5q.

Module QaCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QDw QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE Qa5q.

 

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.


Definition query_owned(addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,Yct addr 20 a ->exists b len,owns b len /\YA b len a.



Definition YRF ceiling(s:state 64 F):=
YaR s bs tx msg fence first owns /\
Ynj s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma YaF3 ceiling(s t:state 64 F):
Yl t=Yl s ->YRF ceiling s ->YRF ceiling t.
Proof.
intros Frame(Tables & C);split.
- change(YaR(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YaeP s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.




Theorem YjZz ceiling(s t:state 64 F)addr:
mapped s ->YRF ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->YRF ceiling t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(YaF3 ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxI ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yv item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(YaF3 ceiling fin t Exit(conj Warm Final)).
Qed.


Theorem YjZu ceiling(s t:state 64 F)addr ret:
mapped s ->YRF ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YRF ceiling t.
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(YaF3 ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxI ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaC(Yv item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(YaF3 ceiling fin t Exit(conj Warm Final)).
Qed.


End CatalogMessageMarks.
End QaCi.

Module QaQu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qsw QlH Qem QiI QdJ Qc4 QeU QhA QdU QbM Qage QSj Qcb QcP QaA QbX Qas Qar QcV Qa4 Qaq Qad Qbm Qb5 Qbn QaT Qa9 Qbb QaO QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import Qbwj QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi.

 

Theorem YfAG {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns(packet protected:word64) (size bytes:N):
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold Yo in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:YdC s hp owns(os++fs)).
{ apply(YahB s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(Ypk s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg(Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(YgU _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:Yne s t bs 80).
{ split;[exact Domain|intros a(L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:Yne s t tx 72).
{ split;[exact Domain|intros a(L & H);apply Keep;[lia|left;lia]]. }
destruct(Ybaj s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh
Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L & H);pose proof(proj1(proj1 Reads)b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
destruct(proj1(proj2 Ix)hp old fresh Ptr Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(IndexReady:Yay t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L & H);pose proof(proj2(proj1 Reads)item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:Yay t hp sitem).
{ pose proof SReady as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp hp _ _ _(table_lanes sitem)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L & H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(YoN s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(YcfE s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold Yo in H';unfold Yo in Top;
rewrite Top in H';injection H' as <-;
destruct(Ypk t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(YchH s t hp hp directory parts parts records zones(w2n fence)item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End QaQu.

Module QaVb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbo QzA QcP QaA Qage QrB QbX Qas QbM Qsw QQ.
Open Scope N_scope.

Import QbhQ Qava QaOE QaCi QaQu.
Theorem YeOf {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(YeOe s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first(w2n fence)owns).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qsw QlH Qem QiI QdJ Qc4 QeU QhA QdU QbM Qage QSj Qcb QcP QaA QbX Qas Qar QcV Qa4 Qaq Qad Qbm Qb5 Qbn QaT Qa9 Qbb QaO QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.

Import Qbwj Qava QaOE QaCi QaQu.
Theorem YfAE {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(YfAG s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index Storage
ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End QaVb.

Module QbSH.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qbf QaR Qv9 QaG Qa9 QaI QY Qa4 Qar Qbx Qad QiI QlH Qd2 QbM QQ.
Open Scope N_scope.

Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma Yc2t base specs rows:
List.Forall2(YaP s base)specs rows ->List.Forall2(YaP t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold YaP,Yaj,Yj in *;now rewrite Dom,Mem.
Qed.
Lemma Ycwe hp r:Yay s hp r ->Yay t hp r.
Proof.
intros(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma YeST hp owns rows:YcS s hp owns rows ->YcS t hp owns rows.
Proof.
intro Rows;apply(Yki s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.

Theorem YkXp bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->
(forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YZ s bs tx msg fence first owns ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
YZ t bs tx msg fence first owns /\YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds)
(hp & parts & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads).
assert(PtrKeep:forall p,Yo s p ->Yo t p).
{ intros p P;unfold Yo;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yc2t;assumption|apply YeST;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yc2t;assumption|apply YeST;assumption|apply Ycwe;assumption|rewrite Index;assumption].
+ refine(Yacm s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready(Ycwe _ _ Ready)).
intros;now rewrite Mem.
+ refine(YoN s t hp hp dir parts parts records zones Dir M Dom Byte(PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl)_ _).
* apply Keys;right;right;right;left;reflexivity.
* intros;now rewrite Mem.
+ intros r I Case;apply Ycwe,Strong;[exact I|].
unfold Yj in Case |- *;now rewrite Mem in Case.
Qed.
End Preservation.
End QbSH.

Module QcFi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qep Qup QIh Qca QiR QLA Qh8 QqQ Qoq Qak Qoc QaY Qa1 QU QY QbhQ QcP Qbo QaA Qas QbM Qage Qsw Qad Qa2 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qblq QbSH QaR Qv9.
Theorem YkSk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->YZ s bs tx msg fence first owns ->
YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Ya s(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qep.epilogue_call,s)=(None,ep) ->Yl ep=Yl s) ->
eval s Yky=Some(ValWord(n2w 1)) ->evaluate(Ybv,s)=(None,t) ->
YZ t bs tx msg fence first owns /\YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling /\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(Ycnv s t Done Epi Kind Run)as(ep & Frame & Finish).
assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(YMG _ _ Finish)(f_equal(@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k)Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(Yao k(fun _=>false)_(YoH,ep)(proj1 Me)K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(YkXp s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T & C).
exact(conj T(conj C Mem)).
Qed.
End QcFi.

Module Quf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Import QbCM Qap QaMQ QaE QAE QdH Qae.
Import Qcht QaN Qchu QfG Qb2 Qm8 QqA Qa1Q.
Import Qb9k QcrZ Qage QaK Qa1.
Import Qv9 QaR.
Import QzJ QcFi QiR Qak.
Definition YaEe {F}(s:state 64 F):=
eval s Yky=Some(ValWord(n2w 1)) /\(eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) \/
exists saved,eval s(Ya7(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End Quf.

Module QchW.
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
Import Qni QAC Qgb Qcf Qbw QdX ProtectedGlobal QbF.
Import QBl QaVb QaCi QhA.
Import QbM Qas Qap.
Example stack_helpers_keep_storage_index:
forallb(preserves_key(Yae true)7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ye94 {F} stmt(s t:state 64 F)fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(Yae true)=FLOOKUP(globals s)(Yae true)).
assert(Frame:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(YtX stmt s P Frame _(Yoq stmt s P Frame YcE _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybw(Yae true)7 f
((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(YAd f Check))
vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Prior).
Qed.

Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (YRF bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.






End PairedStack.
End QchW.

Module QbGn.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaF QaJ QaY QaB Qp5 QU QaaL QjW Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qav QPr QmI QQ QN Qag.
Definition YbCa(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma YeaD off e:off<72 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
YbCa(panLang.Store(Ybnw off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ybnw off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ybnw eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(Ybi _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma Yfqf g p q:YbCa p ->YbCa q ->YbCa(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YhCg p q:YbCa p ->YbCa q ->YbCa(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.

Lemma YhCe:YbCa YcfA.
Proof.
apply Yfqf;[apply YhCg|apply Yfqf].
- apply(YeaD 56);[reflexivity|intros;eexists;reflexivity].
- apply(YeaD 64);[reflexivity|intros;eexists;eassumption].
- apply(YeaD 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma YhCf {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->
(forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaB YcfA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u & Stores & Tail).
destruct(YhCe _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.

Lemma Yi4m {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(YvQ,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(memory z target=memory s target);refine(proj2(YhCf en z bs(n2w 1)target val B _ _ Body)).
- unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QbGn.

Module QbXx.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qbd Qa9u QaGT QaF Qgv QaYA.
Import Qfr QaL Qf5 QcC4 Qg1.
Definition YdA3(pl arr:word 64)(n:N)(a:word 64):Prop:=
a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n /\(a=(arr+n2w(16*j))%w \/a=YpN arr j).
Definition YdA4(pl arr:word 64)(n:N) (m:YxR):heap_assertion.
Proof.
refine {|cells:=YdA3 pl arr n;holds:=fun h=>forall a,YdA3 pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma Yjfv pl arr(bs:word 64)n:
w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->
forall m,owned_below(YdA4 pl arr n m)bs.
Proof.
intros P A B m a[->|[->|(j & J & [->| ->])]];unfold YpN;rewrite Yq;pose proof(w2n_lt bs);lia.
Qed.
Lemma Yjfu {F}(s t:state 64 F)pl arr n(bs:word 64):
memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->
YJI s pl bs ->holds(YdA4 pl arr n(memory s))(memory t) ->
memory t(pl+n2w 40)%w=Word(n2w n) /\YJI t pl bs.
Proof.
intros A N Bound(Room & rows & count & R & C & Small & After & Size & Values)Keep.
rewrite A in R;injection R as <-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,YdA3 pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr & len & P & L & Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End QbXx.

Module QchX.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QbH QjX QdD QmI QbGn Qdh Qc1 Qaf QeY Qaa QkP.
Definition YfoA:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route YfoA(path_mark[declaration_tail;declaration_tail]YmJ)Yib YE5.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yhzh {F}(start s t:state 64 F)pl bs n lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yib s ->follows_route YfoA Yib s YE5 t ->lower<=clock t ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YF<=w2n pl ->
YaG(w2n bs+72)(globals s) ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->
memory s(pl+n2w 40)%w=Word(n2w n) ->YJI s pl bs ->
Ya t(strlit "pl")pl /\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\YJI t pl bs /\YaG(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front(hp & Ptr & Low & High)Pl Ntx Count Rows.
pose proof(Yd3 _ _ _ _ _ Path)as To.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & _ & <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as <-.
assert(Fresh:evaluate(Qc1.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(YvQ,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(YtK start s b lower M B Hit Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)Fresh)as(base & Hp & Ts & Stable & _ & _ & Keep).
unfold Yo in Hp;rewrite Ptr in Hp;injection Hp as <-.
pose proof(YP _ _ _ _ Fresh(path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(Yi4m b c bs a Mb(eq_trans Stable Block)ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Anc).
apply Keep;[assert(88<=w2n YF)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(YbI _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->).
change(locals b=locals s);destruct(YbI _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity. }
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(YWY s c pl bs bs Rows(N.le_refl _));exact Cells|].
destruct(YMe start s b M B Hit Fresh)as(base & stop & _ & _ & Ts' & End & _ & Fit & _).
rewrite Ts in Ts';injection Ts' as <-.
exists stop;split;[|lia].
destruct(YbI _ _ _ _ _ Anc Logic.I)as(vs & body & ls & rt & rv & mid & _ & Look & Run & _ & ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qa2.Ybw(strlit "heap_ptr")3(strlit "track_ancestor_access")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);exact End.
Qed.
End QchX.

Module QdpB.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QjX QdD QmI QbGn Qc1 Qaf QeY Qaa QkP.
Import QgF Qdm Qb2 Qej Qdh QbH.
Definition Ylul(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "lasth")
|Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _)_))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access")
|_=>false end.
Theorem Yhfk {F}(start t:state 64 F)lower site:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(site=YqL \/site=Yib) ->reached QG.entry_call start site t ->lower<=clock t ->
exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yo t hp /\w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros M B U P[->| ->]Site Cut;
eapply(YaTy Ylul _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End QdpB.

Module Qb2Q.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QbH QjX QdD QmI QbGn Qdh Qc1 Qaf QeY Qaa QkP.
Import QdpB QgF QdZ QbXx QET QchX Qdm Qb2 Qej Qe9 QeB.
Definition YcDb {F}(s:state 64 F)pl bs n:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YaG(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\YJI s pl bs.
Definition YbRl {F}(start:state 64 F)lower:=forall call(s t:state 64 F)pl bs n arr,
(call=Yk3 \/ call=Yhl) ->reached QG.entry_call start call s ->
evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->
w2n YF<=w2n pl ->Ya9 start pl ->n<1073741824 ->YcDb s pl bs n ->
memory s(pl+n2w 32)%w=Word arr ->owned_below(YdA4 pl arr n(memory s))bs ->
holds(YdA4 pl arr n(memory s))(memory t).

Local Lemma YgVF {F}(start:state 64 F)lower call s t pl bs n:
mapped start ->YbRl start lower ->(call=Yk3 \/call=Yhl) ->
reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->
Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YF<=w2n pl ->Ya9 start pl ->n<1073741824 ->
YcDb s pl bs n ->YaG(w2n bs+72)(globals t) ->YcDb t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block & Floor & Count & Rows).
pose proof Rows as(Room & arr & cnt & A & C & Small & After & Size & Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A(Yjfv pl arr bs n Room After Size(memory s)))as Keep.
destruct(Yjfu s t pl arr n bs A Count Bound Rows Keep)as(Ct & Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(Yao _ _(proj1 QeY.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run);exact Block end.
Qed.
Definition Ylt3:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route Ylt3(path_mark[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]YmJ)YaW Yib.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Ylvr {F}(s:state 64 F)rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi & _ & Gap & _ & T);specialize(IH hi T);lia]. Qed.
Theorem Yjda input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start Yib site ->YbRl start lower ->
exists pl bs n,Ya site(strlit "pl")pl /\Ya site(strlit "ntx")(n2w n) /\w2n YF<=w2n pl /\n<1073741824 /\YcDb site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(Yd3 _ _ _ _ _ Path)as To.
destruct(YqQ input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)Visit)
as(pl & bs & bo & n & Block & Nibble & Front & Pl & Ntx & Count & Small & Bo & Before & Fit & Rows & lo & buf & stop & Lo & Stop & _ & End & _ & Tables).
pose proof(Ylvr s _ _ lo Tables)as Below.
assert(Layout:YcDb s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(Yre _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path)as PlT.
pose proof(Yre _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path)as NT.
destruct Path as(q & a & [= <-] & E1 & q2 & b & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(Yk3,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(Yhl,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached QG.entry_call start Yke c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached YqL a Yib t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached QG.entry_call start YqL a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(YaH _ _ _ _ Rest);lia).
destruct(Yhfk start a lower YqL M(Yad _ _ _ D)Prior Saved(or_introl eq_refl)Aroot Acut)as(ba & ha & B1 & H1 & L1).
destruct(Yhfk start t lower Yib M(Yad _ _ _ D)Prior Saved(or_intror eq_refl)Root Cut)as(bt & ht & B2 & H2 & L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yao _ _(proj1 block_output_name_checked)(Yk3,s)(proj1 Ms)eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as <-.
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)YaW _ _ _(proj1 Ms)eq_refl To)),Bo in B2;injection B2 as <-.
destruct(YgVF start lower Yk3 s a pl bs n M Calls(or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))First ltac:(pose proof(YaH _ _ _ _ Rest);lia)Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba & Fa & Ca & Ra).
assert(Test:evaluate(YEv,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit E1)E2))as Mb.
pose proof(Yf6 _ YgZ _(proj2(proj2 history_prefix_shape))b c _(proj1 Mb)Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:YcDb c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(YWY a c pl bs bs Ra(N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(YbI _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,bs,n;split;[unfold Ya;rewrite PlT;exact Pl|split;[unfold Ya;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(YgVF start lower Yhl c t pl bs n M Calls(or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold Ya;rewrite <-Loc,PlT;exact Pl|unfold Ya;rewrite <-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qb2Q.

Module QQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Definition YCN {F}(s:state 64 F) :=
exists arr n j pl(base:word 64),
Ya s(strlit "ptxs")arr /\Ya s(strlit "i")(n2w j) /\j<n /\
Yajp s arr n pl /\Y7 s /\Yo s base /\w2n pl<=w2n base.
Definition Ya5y {F}(s:state 64 F)arr n pl:=
Yajp s arr n pl /\exists hp,Yo s hp /\Y7 s /\w2n pl<=w2n hp /\w2n arr+16*n<=w2n hp.
End QQn.

Module QbSI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import extra.
Import QaKv Qbk5 Qfr Qg1 Qc2.
Import asm.
Import lemmas.
Import Qa5 QbB Qo4 QZZ QaF4 QaNQ Qd3 Qaa.
Import Ql7 QaZ Qan.
Definition YaCY:=Dec(strlit "ptxs")One(panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))YezO.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]YmJ YaCY(Seq YeU Ygg).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YfMv {F} k sh e q(s u:state 64 F):
child_run(Dec k sh e q)s q u ->exists v,eval s e=Some v /\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem Yjby {F}(start init:state 64 F):
mapped start ->reached QG.entry_call start(Seq YeU Ygg)init ->
exists s,reached QG.entry_call start YaCY s /\memory init=memory s /\globals init=globals s /\
FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\
forall pl arr,Ya s(strlit "pl")pl ->Yj s pl 32=Word arr ->Ya init(strlit "ptxs")arr.
Proof.
intros M R;destruct(Ye9 _ _ _ _ _ _ transaction_pointer_path(proj1 M)R)
as(s & At & p & mid & [= <-] & First & q & last & [= <-] & Second & _ & <-).
destruct(YfMv _ _ _ _ s mid First)as(v & Read & ->).
destruct(YfMv _ _ _ _ _ last Second)as(i & _ & ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(YbRd s _ _ _ _ Addr Cell Read)as ->.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import QQn.
End QbSI.

Module QanD.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qa9u QaGT QaF Qgv QaYA.
Import Qbzf QJF QcL Qai Qw7 QjC QnT Qjm Qas7 Qbef Qau Qhm.
Import Qg3 QagF QaL Qf5 QaJ Qc7 Qbd.
Import QbH QjX QdD QmI QbGn Qdh Qc1 Qaf QeY Qaa QkP.
Import QbXx QET QchX Qdm Qb2 Qej Qe9 QeB.
Import Qb2Q QQn QbSI.
Definition YbAi(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma YlBe {F}(start t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaCY t ->lower<=clock t ->Y7 t.
Proof.
intros M B U P Visit Cut;eapply(YkX YbAi start t YaCY lower);try eassumption;try reflexivity.
Qed.
Definition YbIC {F}(start:state 64 F)arr n pl:=exists t(bs:word 64),
reached QG.entry_call start YaCY t /\Ya t(strlit "pl")pl /\
Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr /\n<1073741824 /\
w2n YF<=w2n pl /\w2n pl+136<=w2n bs /\w2n arr+16*n<=w2n bs /\YJI t pl bs.
End QanD.

Module QcFj.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qbd Qa9u QaGT QaF Qgv QaYA.
Import QdZ QeY Qah.
Import Qaf QDT Qb8K Qb2K Qih QcE3 QcE2 QanD QbSI.
Local Lemma YiFg input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yzu t ->Ya t(strlit "si")si ->Yho start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(Ye9 _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=Yi)by exact(YN _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }

unfold Ya in S;rewrite SiT in S.
destruct(Ye9 _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(YK1,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbI _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(YcEU input ctxt s0 k v si D At S).
Qed.
Theorem YgwY input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->Yho start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached Yjd en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YdAB input ctxt s0 k en lower D U P ltac:(pose proof(YaH _ _ _ _ Path);lia)Entry)as(si & p & bs & _ & _ & Si & _ & Gap & Obj & _).
destruct(ProofBatch0075.Qa9u.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(Ye9 _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite <-Same;exact Si).
pose proof(YiFg input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV en(strlit "si")0 w V)as(ptr & B & W);unfold Ya in B;rewrite Si in B;injection B as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End QcFj.

Module Qahh.
Import Qan Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QaZ QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Open Scope N_scope.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae.
Import QbR QdB QcJ.
Import QaB Qgs QaOx QaGT Qci Qd5 Qbu.
Import Qgq QaU6 QaNQ QawY.
Import QaY QcN QaM Qe7 Qag Qcv QaZ Qa8 QU.
Import Qc2 Qa2 Qa0 Q6N QaUt QbY QaTF QhD QbL Qab QbP.
Import extra.
Import Qah Qba Qmv Qaa ProtectedGlobal Qgz QcF.
Import Qai Qaj QbjE QaKv.
Import SourceSemantics.
Import Qbd Qa9u QaGT QaF Qgv QaYA.
Import QdZ QeY Qah.
Import Qaf QDT Qb8K Qb2K Qih QcE3 QcE2 QanD QbSI.
Import Qcw QbH Qbzf QcFj.
Fixpoint preserved_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a &&preserved_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b
|_,_=>false end.
Theorem YLz {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
preserved_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(YeV _(_,_)Safe);[eassumption|left;reflexivity].
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.

Definition Ygw8:=spine_route YbAi Yaq.
Local Example pointer_after_output:unique_route Ygw8 YbAi Yaq YaCY /\preserved_slot_route(strlit "pl")Ygw8 Yaq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgDM input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaCY t ->lower<=clock t ->Ya t(strlit "pl")pl ->Yho start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(Ye9 _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
apply(YgwY input ctxt s0 k lower out pl D U P R);[pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia|].
unfold Ya in Pl|-*;rewrite <- (YLz _ _ _ _ _ _ _ Origin Slot(YN _ _ C _ _ R)Path);exact Pl.
Qed.
Theorem YgDO input ctxt s0 k t pl lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaCY t ->lower<=clock t ->Ya t(strlit "pl")pl ->Ya9 start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(Ye9 _ _ _ _ _ _ Origin C Hit)as(out & R & Path).
destruct(YeAP input ctxt s0 k out lower D U P ltac:(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia)R)as(p0 & _ & _ & _ & _ & Nibble & _ & Bind & _).
unfold Ya in Pl,Bind;rewrite(YLz _ _ _ _ _ _ _ Origin Slot(YN _ _ C _ _ R)Path),Bind in Pl;injection Pl as <-;exact Nibble.
Qed.
End Qahh.

Module QEd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn QatM QET QaN QZ QvY QdZ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbXr QbXs QEu QFT Ql7 QdT.
Import Qb9t Qb2L QbCR QfB Qe9 Qb7 QZ3.
Import Qcsd Q0f.
Import QaHX Qe3 Qfd Qlz Qbn.
Import QcFj Qa6H Qbc7 QaZ Qbz QbR QJF QbH QOd Qih.
Import Qdb Qahh.
Definition Ygw7:=spine_route YLb Yaq.
Example beacon_payload_route:unique_route Ygw7 YLb Yaq YaW /\
preserved_slot_route(strlit "pl")Ygw7 Yaq=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YDa input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->Yho start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(YLz _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YgwY input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia.
- unfold Ya in *;rewrite <-Keep;exact Pl.
Qed.
End QEd.

Module Qb2R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qep Qup QIh Qca QiR QLA Qh8 QqQ Qoq Qak Qoc QaY Qa1 QU QY QbhQ QcP Qbo QaA Qas QbM Qage Qsw Qad Qa2 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qblq QaVb QaCi Qava Qab QcO Quf Qni QdO QB8 Qew Qah QIh Qup Qak Qca QaK Qa1 QaQ.



Local Example dispatch_keeps_storage_name:
keeps_key(Yae true)YgW Yz=true.
Proof. vm_compute;reflexivity. Qed.
End Qb2R.

Module QdpC.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Local Abbreviation pop_body:=(Yh guestFn_stack_pop).
Definition Yc14:=Eval vm_compute in match block_bound YI pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound YI pop_body=Some Yc14.
Proof. reflexivity. Qed.

 
Lemma YkFC {F} p(s t:state 64 F)r k:
YaRZ p=true ->code s=Yi ->
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->source_work YI p s=Some k ->k<=1+Yc14.
Proof.
intros Check C Empty Run W;unfold YaRZ in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code Yi(strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as <-;change(1<=1+Yc14);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(Yeds _ _ _ pop_work_limit_checked en)as(j & J & Bnd);apply Ye9r in J;rewrite J in W.
pose proof(Yeqz F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;
injection W as <-;change(1+(j+0)<=1+Yc14);lia.
Qed.
End QdpC.

Module QdpD.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Local Opaque evaluate dispatcher Yi.
Definition Yb8I(p:prog 64)(n:N):=forall F(s t:state 64 F)r k,
code s=Yi ->eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(p,s)=(r,t) ->Yaf r ->source_work YI p s=Some k ->k<=n.

Lemma YkFz f args tail ps b rt n:
FLOOKUP Yi f=Some(ps,(b,rt)) ->YaJ4 b ->Yb8I b n ->
let call:=panLang.Call(Some(None,None))f args in
Yb8I(Seq call tail)(1+YI call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite Yd53 in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as <- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as <- <-;contradiction].
assert(Same:body=b)by(exact(Yai _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in *;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as <- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as <- <-.
fold call in W;rewrite(Ybn YI call)in W;unfold call in W;cbn[work_layer]in W.
unfold Yi4 in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(YaQ YI b en)as(j & J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(YI call+(j+0)))=Some k)in W;injection W as <-;change(1+(YI call+(j+0))<=1+YI call+n);lia.
Qed.

Lemma YkFA name sh e body n:
Yb8I body n ->Yb8I(Dec name sh e body)(YI(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as <- <-;contradiction].
rewrite <-Ybn in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in * end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as <- <-.
destruct(YaQ YI body en)as(j & J);rewrite J in W;injection W as <-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.

Lemma Ylkr {F}(s:state 64 F)k:code s=Yi ->
source_work YI static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=Yh guestFn_require_not_static).
assert(L:lookup_code Yi(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply YwS;vm_compute;reflexivity).
rewrite Ybn in W;cbn[static_check work_layer]in W;unfold Yi4 in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as <-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in *;destruct(evaluate(body,en))as[[o|]u];[destruct o|];
destruct(Yeds YI body 15 eq_refl en)as(j & J & Cap);apply Ye9r in J;rewrite J in W;injection W as <-;change(1+(j+0)<=16);lia.
Qed.
Lemma YkFB tail n:Yb8I tail n ->Yb8I(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite Yd53 in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(YaQ YI static_check s)as(j & J);rewrite J in W;pose proof(Ylkr s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as <-;change(1+j<=17+n);lia|].
destruct(Yf4u s u None C E)as(Same & _).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(YaQ YI tail u)as(h & H);rewrite H in W;injection W as <-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End QdpD.

Module QdpE.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Import QdpC QdpD.

Fixpoint rejection_phrase_quote(fuel:nat)(p:prog 64):option N:=
if YaRZ p then Some(1+Yc14)else match fuel with O=>None|S d=>
match p with
|Dec _ _ _ tail=>option_map(N.add(YI p)) (rejection_phrase_quote d tail)
|Seq(panLang.Call(Some(None,None))f args as call)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)
then option_map(N.add 17)(rejection_phrase_quote d tail)
else match FLOOKUP Yi f with Some(_,(b,_))=>option_map(N.add(1+YI call))(rejection_phrase_quote d b)|None=>None end
|_=>None end end.
Local Opaque evaluate dispatcher Yi YaRZ.
Theorem YkFE fuel:forall p price,rejection_phrase_quote fuel p=Some price ->
YaJ4 p /\Yb8I p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(YaRZ p)eqn:First.
1,3:intros[= <-];split;[exact(YdY4 p First)|intros F s t r k C Zero Run _ W;exact(YkFC p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B);split;[exact(YgRI _ _ _ _ R)|exact(YkFA _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
- apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(YgRK _ R)|exact(YkFB _ _ B)].
- destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R & B).
split;[exact(YgRJ _ _ _ _ _ _ Fn R)|exact(YkFz _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition YeKY op:=match YfR op dispatcher with
|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem YjLN {F} op(s t:state 64 F)r k quote:
YeKY op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
source_work YI dispatcher s=Some k ->YcYS r /\Yl t=Yl s /\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold YeKY in Check.
destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as <-.
destruct(YkFE 4 leaf n Q)as(Reject & Budget).
destruct(YkK _ _ _ Route s Arg)as(_ & Eq & Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(YaQ YI leaf s)as(j & J);rewrite J in W;injection W as <-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End QdpE.

Module Qcso.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Import QdpE.
Definition Ydsa op:option N:=match YfR op dispatcher with
|Some(route,Some(Raise ex e))=>Some(route+YI(Raise ex e))|_=>None end.
Definition YbYj op:=match Ydsa op with
|Some n=>Some n|None=>YeKY op end.
Local Opaque evaluate dispatcher Yi.
Lemma YiuG {F} op(s t:state 64 F)r k quote:
Ydsa op=Some quote ->Ya s(strlit "op")op ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->source_work YI dispatcher s=Some k ->
YcYS r /\Yl t=Yl s /\k=quote.
Proof.
intros Check Arg Run Flow W;unfold Ydsa in Check.
destruct(YfR op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as <-.
destruct(YkK _ _ _ R s Arg)as(_ & Path & Grade);rewrite Path in Run;rewrite Grade in W.
rewrite Ybn in W;cbn[work_layer Ylp]in W;injection W as <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool;injection Run as <- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem Ydto {F} op(s t:state 64 F)r k quote:
YbYj op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
source_work YI dispatcher s=Some k ->YcYS r /\Yl t=Yl s /\k<=quote.
Proof.
unfold YbYj;destruct(Ydsa op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as <-;destruct(YiuG op s t r k n D Arg Run Good W)as(No & Frame & ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(YjLN op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qcso.

Module Qcsp.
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
Import asm.
Import panLang.
Import Qak QaJ Qoc Qyd Qbj Qdu QqQ QZ QaF QiR Qay QaH Qcy Qca Qdi.
Import lemmas.
Import Qbd Qrq QaP QbN QaC QdG.
Definition YdnC {F}(s:state 64 F):=exists pc size,
eval s(Ya7(strlit "ev")0)=Some(ValWord pc) /\eval s(Ya7(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma YiFT {F}(s t:state 64 F)k:
YdnC s ->evaluate(Ygf,s)=(None,t) ->source_work YI Ygf s=Some k ->
Ya t(strlit "done")(n2w 1) /\Yl t=Yl s /\(k=9 \/k=16 \/k=28).
Proof.
intros(pc & size & Pc & Size & Over)E W.
destruct(Ych9 _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)];[split;[apply YaS|auto]|].
destruct(Ych9 _ _ _ _ _ Next J)as[(-> & ->)|(h & More & H & ->)];[split;[apply YaS|auto]|].
destruct(YatD _ _ _ _ _ _ _ More H)as(v & z & g & P & Sel & Work & -> & ->).
change(eval s(Ya7(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as <-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in *.
assert(Gr:eval en(Cmp NotLower(Var Local(strlit "pc"))(Ya7(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:Ya en(strlit "pc")pc)by apply YaS.
assert(B:eval en(Ya7(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _)Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite Ybn in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(YcU _ _ _ _ Sel)as(v & [= <-] & ->).
split;[apply YcI;[discriminate|apply YaS]|split;[reflexivity|right;right;injection Work as <-;reflexivity]].
Qed.
Theorem YiFU {F}(s t:state 64 F)k:
YdnC s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->YbM s t k.
Proof.
intros Ex E W;destruct(YatD _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(YaaR _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
assert(B:YdnC(Ya2 s))by(destruct Ex as(pc & size & P & S & Max);exists pc,size;auto).
destruct(YiFT(Ya2 s)mid j B Sel J)as(Done & Same & Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qcsp.

Module QcFk.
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
Import asm.
Import panLang.
Import Qak QaJ Qoc Qyd Qbj Qdu QqQ QZ QaF QiR Qay QaH Qcy Qca Qdi.
Import Qcsp.
Lemma Yllf {F}(u fin:state 64 F)rest:
Ya u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u /\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(YeF _ On)as(w & Guard & NZ & _).
cbn[Yap eval]in Guard;rewrite Off in Guard;injection Guard as <-;contradiction NZ;reflexivity.
Qed.
End QcFk.

Module QcFl.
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
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qak6 Qoq Qep Qat QaX Qak.
Import Qay QaH QdG Qoc QG9 Qb6.
Lemma YjDG {F}(s:state 64 F)w:
Ya s(strlit "snap")w -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
source_work YI YbOo s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold Ya in A;rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change(source_work YI(Seq YEQ(panLang.Return(Const(n2w 0))))s=Some 7).
assert(E:evaluate(YEQ,s)=(None,s)).
{ unfold YEQ;rewrite evaluate_eqn;cbn[evaluate_body];change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard;rewrite G;reflexivity. }
rewrite Ybn;cbn[work_layer];rewrite E.
rewrite <-Ybn.
assert(L:source_work YI YEQ s=Some 4).
{ unfold YEQ;rewrite Ybn;cbn[work_layer];unfold Qa5.Yal;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.

Import Qnr Qfi Qup.
Lemma YjDF {F}(s t:state 64 F)arg w k:
code s=Yi -> eval s arg=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->
source_work YI(Call(Some(None,None))(strlit "state_restore")[arg])s=Some k ->
k=YI(Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(YBG _ _ _ _ _ E W)as(vs & p & ls & sh & rv & z & j & Args & L & Run & J & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(YbOo,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
erewrite(YjDG _ w)in J;[now injection J as <-|reflexivity|exact Size].
Qed.

Lemma YjDu {F}(s t:state 64 F)w rv k:
code s=Yi -> eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_frame_epilogue)s=Some k -> k<=22.
Proof.
intros C A Size E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(Yax6 p _ _ _ _ _(fun a b v H=>Yih p eq_refl a b _ H)E W)
as(mid & g & h & Choose & G & End & H & ->)end.
rewrite Ybn in H;injection H as <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite Ybn in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
-
destruct(YaQ YI(Call(Some(None,None))(strlit "state_restore")[Ya7(strlit "cur_cont")24])s)as(j & J).
pose proof J as J';rewrite Ybn in J';cbn[work_layer]in J';unfold Ya7,Yfl in J';rewrite J' in G;injection G as <-.
assert(P:j=12)by exact(YjDF s mid(Ya7(strlit "cur_cont")24)w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as <-;change(11<=22);lia.
Qed.

Import Qa1 Qdi QaK Qf2 Qbd Qca Qbj QbN QaY.
Lemma YjDI {F} (s t:state 64 F)w k:
code s=Yi -> Ya s(strlit "done")(n2w 1) ->
eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) -> FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(Ybv,s)=(None,t) -> source_work YI Ybv s=Some k ->
k<=51 /\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Ydcv _ _ _ _ _ _ On E W)as(j & Selected & J & K).
destruct(YaaR _ _ _ _ _ Selected J)as(u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite Ybn in A;injection A as <-.
destruct(YaaR _ _ _ _ _ Remaining B)as(z & c & d & Epi & Cost & Branch & U & ->).
pose proof(Ya6g _ _ w C Snap Size Epi)as Data.
destruct(YBG _ _ _ _ _ Epi Cost)as(vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
pose proof(YjDu(set_locals ls(dec_clock s))fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(R:eval start(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl start) (Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ya7(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in *;rewrite R;reflexivity).
destruct(Ydcv _ _ _ _ _ _ Ctl Branch U)as(h & Finish & H & ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YZv YI 0 YoH 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+g)+(7+h))))in K;lia.
- destruct(Ya3 _ _ _ _ Finish)as(x & _ & More);destruct(Ya3 _ _ _ _ More)as(y & _ & Put).
destruct(YcU _ _ _ _ Put)as(v & [= <-] & ->);apply YaS.
Qed.


Lemma YjDs {F} (s t:state 64 F)w k:
code s=Yi -> eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> YbM s t k -> 4+k<=86.
Proof.
intros C Snap Size Root(mid & u & j & _ & D & Same & Run & J & End & Which).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Same;exact C).
assert(Sm:eval mid(Ya7(strlit "cur_cont")24)=Some(ValWord w))by
(change(eval(Yl mid) (Ya7(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert(Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w))by
(change(FLOOKUP(globals(Yl mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert(Rm:eval mid(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(YjDI mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.

Import Qqe QiR.
Theorem YlF8 {F}(s t:state 64 F)k:
code s=Yi -> Yazf s -> YbM s t k -> 4+k<=86.
Proof.
intros C[K Cases]Step.
assert(R:eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold Yky in K;cbn[eval]in K.
destruct(eval s(Ya7(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as[Clean|(w & A & B)].
- pose proof(Yh28 s t k C Clean R Step);lia.
- exact(YjDs s t w k C A B R Step).
Qed.
End QcFl.

Module Qady.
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
Import Q4M Qblq QcFk Qyd Qcsp Qdi Qdu QaC QcFl.
Definition Yy1 {F}(s:state 64 F):=
(Ygre s \/YdnC s) /\Yazf s.
Theorem YfDT {F}(s t:state 64 F)k:
mapped s ->Yazf s ->
(forall u j,evaluate(YU,dec_clock s)=(None,u) ->source_work YI YU(dec_clock s)=Some j ->YbM(dec_clock s)u j) ->frame_trace s t k ->
k<=90 /\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s /\
evaluate(YoH,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Kind & Quiet)AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in *.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(YlF8 step u j(proj1 M)(conj Kind Quiet)Cleanup)as Price.
destruct Cleanup as(mid & last & h & Select & Done & Frame & Finish & _ & Last & _).
change(Yl mid=Yl s)in Frame.
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ intros ep Epi;destruct Quiet as[Clean|(w & Snap & Count)].
- apply(YbcC mid ep Cm);[change(eval(Yl mid)(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(Ya6g mid ep w Cm);[change(eval(Yl mid)(Ya7(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|
rewrite(f_equal(@globals _ _)Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid Yky=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x Yky)Frame)Kind)).
destruct(Ycnv mid last Done Same Km Finish)as(ep & Ep & Root).
assert(Off:Ya u(strlit "go")(n2w 0)).
{ destruct(YdH _ _ _ _ _ _ Iter)as(v & after & [= <-] & Body & ->).
destruct(Ya3 _ _ _ _ Body)as(first & Take & Next).
change(evaluate(Ygf,Ya2 step)=(None,first))in Take;rewrite Select in Take;injection Take as <-.
change(evaluate(Ybv,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as <-.
apply YcI;[discriminate|exact(Yatr ep last Root)]. }
destruct(Yllf _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem YfYA {F}(s t:state 64 F)k:
mapped s ->Yy1 s ->frame_trace s t k ->
k<=90 /\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s /\
evaluate(YoH,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M(Needs & Unmodified);apply YfDT;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in *.
destruct Needs as[[H|H]|Ex];[exact(YiZD step u j H Iter J)| |exact(YiFU step u j Ex Iter J)].
destruct(YdZn step u j H Iter J)as(mid & z & h & S & D & Eq & R & W & Last & Cost);exists mid,z,h;auto 10.
Qed.
Theorem YbY8 {F}(s t:state 64 F)rv k:
mapped s ->Yy1 s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
k<=95 /\(Yl t=Yl s \/exists ep fin,Yl ep=Yl s /\
evaluate(YoH,ep)=(None,fin) /\Yl t=Yl fin).
Proof.
intros M Ready Run Work;destruct(YaDW s t rv k Run Work)as(fin & j & Trace & End & ->).
destruct(YfYA(set_var(strlit "go")(ValWord(n2w 1))s)fin j M Ready Trace)as(Bound & [Same|(ep & last & Eq & Root & Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.

Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YiLT(s t:state 64 F)rv:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yy1 s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(YaQ YI driver s)as(k & Work).
destruct(proj2(YbY8 s t rv k M Ready Run Work))as[Same|(ep & fin & E & Root & Back)].
- split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
destruct(YdTx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep fin Me Owned Room Root(YfV s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G & W).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qady.

Module QchY.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Import Qcso Qa1 Qdi QaK Qca Qdu.
Definition Ydtr(op:word 64):=option_map(fun j=>44+j+95) (YbYj op).
Theorem YiAv {F}(s t:state 64 F)k:
code s=Yi ->eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~YbM s t k ->
(forall pc(b:word 8),eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
exists price,YbYj(w2w b)=Some price) ->
Y5A t /\exists pc(b:word 8)cap,eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
Ydtr(w2w b)=Some cap /\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(YcUX s t k C Run W)as[Clean|(pc & b & z & j & Pc & Fetch & J & Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price & Price).
set(en:=YaY(Ybj(Ya2 s)pc)(w2w b))in *.
destruct Either as[(rv & E & _)|(ex & h & E & Stopped & Handler & Cost)].
- exact(False_rect _(proj1(Ydto _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(Ydto _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold Ydtr;now rewrite Price|lia]]]].
Qed.
Definition Yeqm:=
List.map(fun b=>Ydtr(n2w(N.of_nat b))) (List.seq 0 256).


Definition YeVm:=List.fold_right(fun(q:option N)n=>match q with Some k=>N.max k n|None=>n end)0.
Definition YclS:=Eval vm_compute in YeVm Yeqm.


Lemma Yiz8:YeVm Yeqm=YclS.
Proof. vm_compute;reflexivity. Qed.
Lemma YjEq qs k:List.In(Some k)qs ->k<=YeVm qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros[E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem Yiz9(b:word 8)cap:Ydtr(w2w b)=Some cap ->cap<=YclS.
Proof.
intros Price;rewrite <-Yiz8;apply YjEq.
unfold Yeqm;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End QchY.

Module QdpF.
Import Qa2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Import Qcso QchY Qa1 Qdi QaK Qca Qdu QeO QfF.
Theorem YiAp {F}(s t:state 64 F)k:
code s=Yi ->eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~YbM s t k ->
(forall pc(b:word 8),eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
exists price,YbYj(w2w b)=Some price) ->
exists en last rv err,Yl en=Yl s /\Ya en(strlit "err")err /\
evaluate(Ymd,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof.
intros C Empty Run W Op Byte.
destruct(Ynt s t k C Run W)as[Clean|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price & Price).
set(site:=Ybj(Ya2 s)pc)in *.
destruct(YgY site u _ j C Fetch Call Grade)as(z & g & J & [(rv & E & _)|(ex & h & E & Handler & H & _)]).
- exact(False_rect _(proj1(Ydto _(YaY site(w2w b))z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(Ydto _(YaY site(w2w b))z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u ex Cz eq_refl Handler)as(err & ls & v & rv & Id & Arg & Body & Finish).
exists(set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End QdpF.

Module QdpG.
Import QdpF.
Import Qa2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Que QaV Qac QQl Qak QacE Qam.
Import Qcso QchY Qa1 Qdi QaK Qca Qdu QeO QfF QhH QbF QaE QAB Qqe QiR Qah QQ.
Theorem YiAu {F}(s t:state 64 F)k:
code s=Yi ->eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->~YbM s t k ->
(forall pc(b:word 8),eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
exists price,YbYj(w2w b)=Some price) ->
exists en last rv err,Yl en=Yl s /\Ya en(strlit "err")err /\
evaluate(Ymd,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last.
Proof. exact(YiAp s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)Ymd)
[strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiEC {F}(s t:state 64 F)ev rec err rv w:
mapped s ->Ybd s ->YD s ev ->YG ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->Yazf t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(Ynl s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys & Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & H & _);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(Ya7(strlit "cur_cont")i)=eval s(Ya7(strlit "cur_cont")i)).
{ intros i B No;unfold Ya7;cbn[eval];rewrite(Ydy s _ _ _ Cur),(Ydy t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(YfsQ ev rec rec i Gap Fit(or_introl eq_refl)B No))|];reflexivity. }
split;[unfold Yky;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End QdpG.

Module Qadz.
Import Qcso.
Import QfF.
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
Import Q4M Qblq QcFk Qyd Qcsp Qdi Qdu QaC QcFl.
Import Qady QdpG QchY Qcf QeO Qbv QaE.
Definition YkoS {F}(s:state 64 F):=forall pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) ->
exists price,YbYj(w2w b)=Some price.
Definition YzB {F}(s:state 64 F):=exists ev rec w,
YD s ev /\YG ev /\scratchStart<=w2n rec /\Ybd s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev /\
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\
eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) /\YkoS s.

Theorem Yb3w {F}(s t:state 64 F)rv k(P:state 64 F->Prop):
mapped s ->YzB s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work YI driver s=Some k ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall x y,mapped x ->evaluate(YoH,x)=(None,y) ->P x ->P y) ->
(forall en last err val,Yl en=Yl s ->Ya en(strlit "err")err ->
evaluate(Ymd,en)=(Some(panSem.Return val),last) ->P en ->P last) ->
P s ->k<=99+YclS /\P t.
Proof.
intros M(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Kind & Snap & Count & Empty & Byte)Run Work Frame Finish Handler Ps.
destruct(YaDW s t rv k Run Work)as(fin & j & Trace & End & ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Final:forall(a b:state 64 F),mapped a ->P a ->
(Yl b=Yl a \/exists ep last,Yl ep=Yl a /\evaluate(YoH,ep)=(None,last) /\Yl b=Yl last) ->P b).
{ intros a b Ma Pa[Same|(ep & last & E & Root & Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(Yl ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+YclS);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in *.
assert(Um:Yazf head).
{ split;[unfold Yky;cbn[eval];change(eval head(Ya7(strlit "cur_cont")16))with(eval s(Ya7(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(YbM step u j))as[Cleanup|Non].
+ assert(All:forall z n,evaluate(YU,dec_clock head)=(None,z) ->source_work YI YU(dec_clock head)=Some n ->YbM(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as <-;injection W as <-;exact Cleanup. }
destruct(YfDT head fin _ M Um All(frames_stepped head u fin j rest On Iter J Tail))as(B & Ef).
split;[lia|exact(Frame fin t End(Final head fin M(Frame s head eq_refl Ps)Ef))].
+ destruct(YiAv step u j(proj1 M)Empty Iter J Non Byte)as(Stop & pc & b & cap & Pc & Fetch & Price & Cost).
destruct(YiAu step u j(proj1 M)Empty Iter J Non Byte)as(en & last & val & err & Begin & Arg & Body & Last).
change(Yl en=Yl s)in Begin.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(YP _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Last;exact Ml).
assert(After:Yazf last).
{ apply(YiEC en last ev rec err val w Me);try assumption;
match goal with |- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(Yl en));rewrite Begin;assumption end end. }
assert(Settled:Yy1 u)by(split;[left;right;exact Stop|change(Yazf(Yl u));rewrite Last;exact After]).
destruct(YfYA u fin rest Mu Settled Tail)as(Bound & Ef).
pose proof(Yiz9 b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qadz.

Module QdpH.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import QchW QaCi QaA Qas QhA QaVb QB8 Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qadz Qady Qoc QqQ QaE QaQ QdO QchY QbF.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G := (YRF bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.







End PairedDispatch.
End QdpH.

Module Qbes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import QfF.
Import QchW.
Import QbF.
Import Qay.
Import QaH.
Import Qaj.
Import QEd.
Import Qrk.
Import Qb7.
Import Qb2.
Import Qai.
Import Qaa.

Import Qbh.
Import QaE.
Import Qash.
Import Qep Qup QIh Qca QiR QLA Qh8 QqQ Qoq Qak Qoc QaY Qa1 QU QY QbhQ QcP Qbo QaA Qas QbM Qage Qsw Qad Qa2 ProtectedGlobal Qah Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qblq QaVb QaCi Qava Qab QcO Quf Qni QdO QB8 Qew Qah QIh Qup Qak Qca QaK Qa1 QaQ.



Local Example dispatch_keeps_storage_name:
keeps_key(Yae true)YgW Yz=true.
Proof. vm_compute;reflexivity. Qed.

Import Qb2R QcO QqQ QbA QY.

 
Definition YbR2 {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(Y8(memory s)tx 40).

 




 




Import Parameters.
Import QdpH Qadz Qady Qni.
 
End Qbes.

Module Qbb5.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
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
Import QacW QcD.
Lemma YfS6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yd5 s(Y8(memory s)msg 152) ->
Yd5 s(Y8(memory s)msg 160) ->
exists other,YawA s hp msg other.
Proof.
intros(h & old & fresh & warm & H & Al & Hi & Bs & Tx & Fence & Msg & Bound & BG & TG & Bl & Tr & W & G & ND & Owned)Heap EA EB.
unfold Yo in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(Yj s msg 152=Word(Yv a))in Sa;change(Yj s msg 160=Word(Yv b))in Sb.
unfold Y8 in EA,EB;unfold Yj in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qbb5.

Module QlT.
Import QaA QCt Qbo.
Import Qaz.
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
Import Qgh QbD QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import Qbq6 QalC QaWI Qdm Qir.
Import Qbb5 QacW QaG QcD QbA Qanb.
Definition Ybx {F}(s:state 64 F)msg:=
w2n msg+176<=w2n(Y8(memory s)msg 152) /\w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160).
Lemma YeAM input ctxt s0 k wrapper msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yg0 wrapper ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->
Ybx wrapper msg.
Proof.
intros D start W U P Time Name;destruct(Yada input ctxt s0 k wrapper msg lower D W U P Time Name)
as(a & b & hp & (_ & A) & (_ & B) & _ & Low & Order & _).
unfold Ybx,Y8;unfold Yj in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma YqU {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->(forall addr,YA msg 176 addr ->memory t addr=memory s addr) ->
Ybx s msg ->Ybx t msg.
Proof.
intros Fit Keep;unfold Ybx,Y8;rewrite !Keep by(unfold YA;rewrite Yq by lia;lia);trivial.
Qed.
End QlT.

Module QpZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs(fun c=>c=ws)).
Definition YhA(s:state 64 F):=mapped s /\ inv s /\ Yj s bo 24=Yj first bo 24 /\ YpD s bs bo arr.
Local Abbreviation guard:=YhA.
Lemma Yarl u v:Yl v=Yl u ->guard u ->guard v.
Proof.
intros E(Mu & Iu & Word & Rows);split.
- change(mapped(Yl v));rewrite E;exact Mu.
- split;[exact(Yakr bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(Yj(Yl v)bo 24=Yj first bo 24)|change(YpD(Yl v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem YbZ6 en:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) ->
reached QG.entry_call start Yar en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(Yb7M start lower guard Yarl _ Body en M At Cut Seed).
intros u v rv Site Run T(Mu & [Out Cat] & Word & Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YdqZ start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E & End).
split;[exact(YP _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YdqY start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YcNI start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Loop.
End QpZ.

Module QamY.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck QT QU QJ Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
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
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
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
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qas.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YcPu(bs bo:word 64)(b:word 64)(n:N):Prop:=
b=YE bs /\n=w2n bo-w2n(YE bs).










 



 



 



 
End QamY.

Module QJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn QatM QET QaN QZ QvY QdZ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbXr QbXs QEu QFT Ql7 QdT Qfd Qe3.
Import Qly Qa9 Qcb QgA Qar QaO Qbx QdR Qbb Qae.
Theorem YdAx {F}(s:state 64 F)bs bo arr:
sourceBase<=w2n bs ->YrC s bs ->w2n(YE bs)<=w2n bo ->YpD s bs bo arr.
Proof.
intros Low(Room & Key & Order)Before hp items Bind Ready.
destruct(YaJQ s bs(YE bs)(block_rows++[YaC])(Yaa bs(n2w 80))
ltac:(lia)YbbP Order)as(initial & Fields & Ordered).
assert(Eq:items=initial).
{ apply(Yt9 s hp(YE bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(Y8k s _ _ _ item Ordered I)as(stop & _ & Max & R);exact(Yawl s stop _ item R Max). }
subst items;apply(YjT7 _ _ _ _ _ _ Ordered);now left.
Qed.

Theorem Yafb input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
Yl first=Yl b ->YbO first bo arr pl rows n bs ws ->
sourceBase<=w2n bs /\YrC first bs /\w2n(YE bs)<=w2n bo.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(YajB input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(YfZ start b0 b(evaluate_decls_functions _ guestAst s0 D)B0 At));subst b0.
destruct Catalog as((Bs & _ & _ & Rlo & Rend & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
destruct W as(_ & Owner & _).
change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs))in Bs;rewrite Frame in Bs.
change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(Yl f0))(strlit "bo")=Some(ValWord out))in Name;rewrite Fm in Name.
change(FLOOKUP(globals(Yl first))(strlit "bo")=Some(ValWord bo))in Bo;rewrite Frame in Bo.
rewrite Bo in Name;injection Name as <-.
split;[lia|split;[|lia]].
change(YrC(Yl first)owner);rewrite Frame,<-Fm;exact Initial.
Qed.

Theorem YazM input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
Yl first=Yl b ->YbO first bo arr pl rows n bs ws ->
YpD first bs bo arr.
Proof.
intros D start Sys Cut U P At Frame Catalog.
destruct(Yafb input ctxt s0 k sys lower b first bs pl rows n bo arr ws D Sys Cut U P At Frame Catalog)
as(Low & Initial & Bound);exact(YdAx first bs bo arr Low Initial Bound).
Qed.
End QJO.

Module Qxb.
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
Import QN QT QJ QQ QG Qab Qa8 Qaa Qdb Qo4 Qqh Qbl Qb0 QaZ QaM Qag Qd5 Qcv.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YbRr:=spine_route YmJ YkD.
Example systems_loop_route:unique_route YbRr YmJ YkD(Seq YeU Ygg).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YNz {F}(start initial:state 64 F):
mapped start ->reached QG.entry_call start(Seq YeU Ygg)initial ->
exists first,reached QG.entry_call start YkD first /\
follows_route YbRr YkD first(Seq YeU Ygg)initial.
Proof. intros M At;exact(Ye9 _ _ _ _ start initial systems_loop_route(proj1 M)At). Qed.
Import Qd5 Qcv.
Definition Yep4:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition YiyV:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[Const(n2w 1)].
Definition Yds5(p:prog 64):=match p with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YcII(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[]=>bool_decide(f=strlit "state_fresh_tx")
|panLang.Call(Some(None,None))f[Const n]=>bool_decide(f=strlit "track_ancestor_access") && bool_decide(n=n2w 1)
|panLang.Call(Some(None,None))f[_;_;_]=>bool_decide(f=strlit "process_unchecked_system_transaction")
|_=>false end.
Lemma Ydnf p:YcII p=true ->p=Yep4 \/p=YiyV \/Yds5 p=true.
Proof.
destruct p;try discriminate;unfold YcII;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate;
intros Check;repeat match type of Check with _ && _=true=>apply andb_true_iff in Check as[Check Num]end;
try apply bool_decide_spec in Check;try apply bool_decide_spec in Num;subst;auto using eq_refl.
Qed.
Fixpoint loop_prefix_check(p:prog 64):bool:=if YmJ p then true else match p with
|Dec _ _ _ q=>loop_prefix_check q
|Seq a b=>(Ylk no_reads a ||YcII a) && loop_prefix_check b
|_=>false end.
Example system_effects_checked:
spine_check YbRr YmJ YmJ YkD=true /\loop_prefix_check YkD=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yjzl {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yx a=Yx b ->P a ->P b) ->
(forall a u v,YcII a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YmJ target fin p s ->loop_prefix_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[loop_prefix_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[loop_prefix_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(Yf6 _(@YgZ F)_ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[loop_prefix_check]in Check;rewrite H in Check;discriminate Check.
Qed.
End Qxb.

Module Qt6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qb7 Qrg QW0 QeC Qwp QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS QtO Qd2 Qc4 Qpv Qac QPr Qbs Qav Qc0 Qbi Qdh Qej Qdm Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qly Qrg Qn7 QgA Qbb Qbx Qa9 Qcb Qar Qbm QcV Qmu QhW Qaq QaL.
Lemma YdYn {F}(s t:state 64 F)bs pl rows n bo arr c hp property:
YbO s bo arr pl rows n bs c ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->Y42 s t hp bs ->
YtS s bs property ->YtS t bs property.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _)H Dom Byte Keep Sep.
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BindT:List.Forall2(YaP t bs)(block_rows++[YaC])items).
{ eapply(ProofBatch0069.Qrg.YeDe s t hp hp bs);[reflexivity|exact Dom|exact Keep|split;lia|exact Bind]. }
assert(G:YdC t hp(YB9 bs pl rows n log bo arr buf)items).
{ apply(YwA s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros q b len a In S(Lo & Hi).
pose proof(Yc1 s hp q b len(proj1(proj1 Group q In))S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
pose proof(proj2(proj1 Group q In)bs 80 b len(or_introl(conj eq_refl eq_refl))S)as Apart.
unfold YS in Apart;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(Yt9 t top hp bs _ xs items Slots BindT Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.




Theorem Yfqd {F}(s t:state 64 F)bo arr pl rows n bs cell property:
mapped s ->evaluate(YvQ,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->YtS s bs property ->YtS t bs property.
Proof.
intros M Run C Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold Yo in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(YW7 en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
eapply(YdYn s(set_locals(locals s)last)bs pl rows n bo arr cell hp property C H Dom Byte);[|exact Sep].
intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem YhCb {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(YvQ,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->YpD s bs bo arr ->YpD t bs bo arr.
Proof. exact(Yfqd s t bo arr pl rows n bs cell(YaoF bo arr)). Qed.
End Qt6.

Module QJe.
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
Import QN QT QJ QQ QG Qab Qa8 Qaa Qdb Qo4 Qqh Qbl Qb0 QaZ QaM Qag Qd5 Qcv.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qxb QKt QaN Qam Qlz Qdm.
Local Abbreviation loop_entry:=(Seq YeU Ygg).
Local Example distinct_systems_to_loop:route_distinct YbRr YkD=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ycdh {F}(start u v:state 64 F):
mapped start ->reached QG.entry_call start loop_entry u ->
reached QG.entry_call start loop_entry v ->u=v.
Proof.
intros M A B;destruct(YNz start u M A)as(b & R & P).
destruct(YNz start v M B)as(c & S & Q).
assert(E:b=c)by(exact(YfZ start b c(proj1 M)R S));subst c.
exact(YdvZ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M R))distinct_systems_to_loop P Q).
Qed.

Theorem Yapy {F}(start en init:state 64 F)lower:
mapped start ->reached QG.entry_call start Yar en ->lower<=clock en ->
reached QG.entry_call start loop_entry init ->lower<=clock init.
Proof.
intros M At T R.
destruct(YJp start en M At)as(i & head & j & ls & rv & ret & I & P & _).
rewrite <-(Ycdh start i init M I R).
exact(N.le_trans _ _ _ T(YaH _ _ _ _ P)).
Qed.
End QJe.

Module QSO.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QG QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK Qwk.
Open Scope N_scope.

Definition Yk4 {F}(s:state 64 F)bs bo:=
YtS s bs(fun items=>forall row,List.In row items ->Yat(YcPu bs bo)row).

Theorem Yinj {F}(start s t:state 64 F)lower bs pl rows n bo arr ws rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ypd s ->evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->
YbO s bo arr pl rows n bs ws ->Yk4 s bs bo ->Yk4 t bs bo.
Proof.
intros M B U P Cut At Run C Gap.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YbdE start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(proj2(Yb4M s t bs pl rows n bo arr ws h _ C H Dom Byte Older Gap)).
Qed.

Theorem Ybsa {F}(start first en:state 64 F)lower bo arr pl rows n bs ws:
let guard:=YhA first bo arr pl rows n bs ws in
let combined:=fun u=>guard u /\Yk4 u bs bo in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->combined init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->combined u ->combined v) ->
reached QG.entry_call start Yar en ->lower<=clock en ->combined en.
Proof.
intros guard combined M B U P Init Body At Cut.
refine(Yb7M start lower combined _ _ Body en M At Cut Init).
- intros u v E[G Gap];split;[exact(Yarl _ _ _ _ _ _ _ _ u v E G)|].
change(Yk4(Yl v)bs bo);rewrite E;exact Gap.
- intros u v rv Site Run T[(Mu & [Out Cat] & Word & Receipt)Gap].
destruct(YdqZ start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Receipt)as(E & End).
split;[|exact(Yinj start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Gap)].
split;[exact(YP _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+ exact(YdqY start u v lower rv bo arr(n2w 0)M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Site Run Out).
+ intros c C;exact(YcNI start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.

Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QvY QN QT.
Lemma YaBM {F}(s:state 64 F)bs bo:
sourceBase<=w2n bs ->YrC s bs ->Yk4 s bs bo.
Proof.
intros Low Init hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(YdAx s bs(YE bs)bo Low Init(N.le_refl _)hp items Bind Ready row In x k Seg)as Apart.
unfold YS,Yc5 in *;lia.
Qed.




Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.




Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
End QSO.

Module QalR.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YaTv(p:prog 64):=match p with DecCall _ _ f _(Seq Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "decode_transaction") && bool_decide(g=strlit "process_transaction")|_=>false end.
Example decoder_after_block_record:
forallb(cut_entry Yid YaTv Yvo)(functions guestAst)=true /\
Ye0 Yid YaTv Yvo QG.entry_call=true /\
Ye0 Yid YaTv Yvo Yd1=false /\
forallb(YaE YaTv Qct.writer_family)(functions guestAst)=true /\
excludes_site YaTv Qct.writer_family YtI=true /\
forallb(YaE YaTv YMV)(functions guestAst)=true /\excludes_site YaTv YMV YpV=true /\
YaTv Yaq=false /\YaTv(Seq YpV YrY)=false /\YaTv Yd1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdBG {F}(start s:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yd1 s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp /\w2n bo+88<=w2n hp.
Proof.
intros M B Prior Saved At Time Bo.
destruct(YaTy YaTv Yd1 start s lower decoder_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:Y7 s).
{ eapply(YkX YaTv start s Yd1 lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ord|apply Room]].
Qed.
End QalR.

Module QaS6.
Import QU.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import Qbl QL1 QYt QaZ QbB Qmb.
Import Qcq5.
Definition YbiC {F}(start:state 64 F)lower bo off limit:=
forall initial head j finish en z rv,reached QG.entry_call start(Seq YeU Ygg)initial ->
earlier_transactions initial head j ->N.of_nat j<limit ->Yal tx_guard head=true ->
evaluate(Yd1,dec_clock head)=(None,finish) ->reached Yd1(dec_clock head)Yar en ->
Ya en(strlit "index")(n2w(N.of_nat j)) ->evaluate(Yar,en)=(Some(panSem.Return rv),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z(bo+n2w off)%w=memory en(bo+n2w off)%w.


Theorem Ykho {F}(start initial head:state 64 F)j lower bo off limit:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->YbiC start lower bo off limit ->
reached QG.entry_call start(Seq YeU Ygg)initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->lower<=clock head ->N.of_nat j<=limit ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\memory head(bo+n2w off)%w=memory initial(bo+n2w off)%w.
Proof.
intros M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Init Bo Small Cut Bound;[auto|].
rewrite Nat2N.inj_succ in Bound.
assert(Loop:reached QG.entry_call start YeU initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Loop(YakH _ _ _ Past))as Visit.
destruct(YcXa _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Init Bo Small ltac:(lia)ltac:(lia))as(Bp & Old).
pose proof(Yc2h _ _ _ Past(Ycxm _ _ M Init))as Ix.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
destruct(Yf9B(dec_clock prior)finish(N.of_nat j) (proj1 Mi)Ix Run)
as(d & dz & en & z & val & rv & DecodeAt & Decode & Min & Reach & Index & Men & Body & Out & _ & Gin).
destruct(YdBG start(dec_clock prior)lower bo M B U P Iter ltac:(lia)Bp)
as(hp & fp & sp & Ptr & Ord & Room).
assert(Pd:YaL d hp fp sp)by(unfold YaL;rewrite Gin;exact Ptr).
destruct(Yau9 d dz hp fp sp val(bo+n2w off)%w(path_mapped _ _ _ _ Mi DecodeAt)Pd Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)
as(_ & _ & _ & _ & Input).
pose proof(YaN _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")YnH Yd1=true)Reach))as Name.
pose proof(Frame initial prior j finish en z rv Init Past ltac:(lia)Guard Run Reach Index Body ltac:(lia) (eq_trans Name Bp))as Keep.
split.
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1(path_mapped _ _ _ _ M Iter)) (eq_refl:keeps_key(strlit "bo")YnH Yd1=true)_ _ Run);exact Bp.
- rewrite Out,Keep,Men,Input,Min;exact Old.
Qed.
Theorem YeV7 {F}(start en:state 64 F)lower bo off i:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->YbiC start lower bo off i ->
reached QG.entry_call start Yar en ->Ya en(strlit "index")(n2w i) ->i<2^32 ->lower<=clock en ->off+8<=88 ->
exists initial,reached QG.entry_call start(Seq YeU Ygg)initial /\
reached(Seq YeU Ygg)initial Yar en /\
(FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->
memory en(bo+n2w off)%w=memory initial(bo+n2w off)%w).
Proof.
intros M B U P Frame Site Ix Cap Cut Small.
destruct(Ybja start en M Site)as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(YcNG start u M Dispatch)as(iter & ls & rv & last & At & Inner & Call & Decode & G2 & Mem2 & Dom2 & Iv).
destruct(Yks _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(Ybi6 start head M Loop)as(initial & j & Init & Past).
assert(Branch:reached Yd1(dec_clock head)Yar en)by(eapply reached_child;eassumption).
pose proof(YaH _ _ _ _ Branch)as Time.
assert(Visit:reached QG.entry_call start YeU initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
exists initial;split;[exact Init|split].
- eapply Yn;[|exact Branch]. eapply reached_child;[|exact Edge].
eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(YakH _ _ _ Past)].
- intro Bo;assert(CutHead:lower<=clock head)by(change(clock en<=clock head-1)in Time;lia).
pose proof(Yc2h _ _ _ Past(Ycxm _ _ M Init))as Ordinal.
assert(Same:N.of_nat j=i).
{ assert(J:Ya en(strlit "index")(n2w(N.of_nat j)))by(unfold Ya;rewrite Index,Iv;exact Ordinal);unfold Ya in Ix,J;rewrite J in Ix;injection Ix as Eq.
pose proof(YeSx _ _ _ Past(proj2(path_mapped _ _ _ _ M Init)))as(_ & Rank).
pose proof(Ydc4 initial)as R;assert(YaSh<18446744073709551616)by(vm_compute;reflexivity).
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;exact Eq. }
destruct(Ykho start initial head j lower bo off i M B U P Frame Init Past Bo Small CutHead ltac:(lia))as(Bh & Eh).
destruct(YdBG start(dec_clock head)lower bo M B U P At ltac:(lia)Bh)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yau9(set_locals ls(dec_clock(dec_clock head)))last hp fp sp rv(bo+n2w off)%w Mi Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia)Decode)as(_ & _ & _ & _ & Keep).
rewrite Mem,Mem2,Keep;exact Eh.
Qed.
End QaS6.

Module QGI.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QalR Qsf QbJj.
Import SourceSemantics.


Import QU.

Import Qo4 QZZ QaN.
Import Qbl QL1 QYt QaZ QbB Qmb.
Import Qcq5.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam QG.
Import QalR Qsf QbJj.
Import Qa5 Qba Qah Q2j QbJc Qok Qaa QaW Qrw Qb4.
Import QaS6.

Example environment_name_checked:forallb(Qah.entry_ok(strlit "be")YnH)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YlAR input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yar en ->lower<=clock en ->
exists iter,reached QG.entry_call start Yd1 iter /\reached Yd1 iter Yar en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals iter)(strlit "be") /\
forall bo target,FLOOKUP(globals iter)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->memory en target=memory iter target.
Proof.
intros D start M B Prior Saved At Time.
destruct(Ybja start en M At)as(u & U & Edge & Ge & Me & _ & _).
destruct(YcNG start u M U)as(iter & ls & rv & last & Iter & IU & Entry & Dec & Gu & Mu & _ & _).
pose proof(Yn _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as IE.
pose proof(YaH _ _ _ _ IE)as Ct.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
exists iter;split;[exact Iter|split;[exact IE|split]].
- exact(proj2(Yam _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")YnH Yd1=true)IE)).
- intros bo target Bo Small.
destruct(YdBG start iter lower bo M B Prior Saved Iter ltac:(lia)Bo)as(hp & fp & sp & Ptr & Ord & Room).
destruct Entry as(vs & Args & Look & Ls).
assert(Md:mapped(set_locals ls(dec_clock iter)))by exact Mi.
destruct(Yau9 _ last hp fp sp rv target Md Ptr Ord ltac:(lia)Dec)as(_ & _ & _ & _ & Keep).
rewrite Me,Mu,Keep;reflexivity.
Qed.

 
Definition YaoV {F}(start:state 64 F)lower:=forall en z rv be,
reached QG.entry_call start Yar en ->evaluate(Yar,en)=(Some(panSem.Return rv),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "be")=Some(ValWord be) ->memory z(be+n2w 32)%w=memory en(be+n2w 32)%w.

 
Theorem Yjjv input ctxt s0 k s t lower bo target work:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yd1 s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n target+8<=w2n bo ->
evaluate(Yd1,s)=(None,t) ->source_work YI Yd1 s=Some work ->
exists entry z rv,reached Yd1 s Yar entry /\ evaluate(Yar,entry)=(Some(panSem.Return rv),z) /\ memory entry target=memory s target /\Yx t=Yx z.
Proof.
intros D start M B Prior Saved At Time Bo Small Run Work.
destruct(YdBG start s lower bo M B Prior Saved At Time Bo)as(hp & fp & sp & Ptr & Ord & Room).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YbEt s t work(proj1 Ms)Run Work)as(d & dz & en & z & tx & rv & cost & proc & Decode & _ & _ & Dom & Code & InMem & OutMem & EndMem & Exec & _ & _ & Reach & _).
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
assert(Pd:YaL d hp fp sp)by(unfold YaL;rewrite(f_equal snd InMem:globals d=globals s);exact Ptr).
exists en,z,rv;split;[exact Reach|split;[exact Exec|split;[|exact EndMem]]].
destruct(Yau9 d dz hp fp sp tx target Md Pd Ord ltac:(lia)Decode)as(_ & _ & _ & _ & Keep).
rewrite(f_equal fst OutMem:memory en=memory dz),Keep.
exact(f_equal(fun g=>fst g target)InMem).
Qed.

Lemma YiyU input ctxt s0 k initial head j lower bo be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->YaoV start lower ->
reached QG.entry_call start YeU initial ->earlier_transactions initial head j ->
FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->lower<=clock head ->
FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals head)(strlit "be")=Some(ValWord be) /\
memory head(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Loop Hist;revert Loop;induction Hist as[s|initial prior finish j Past IH Guard Run];intros Loop Bs Be Small Cut;[auto|].
pose proof(Yn _ _ _ _ _ _ Loop(YakH _ _ _ Past))as Visit.
destruct(YcXa _ _ _ _ Visit Guard Run)as(Iter & Next).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;change(clock finish<=clock(dec_clock prior))in Clock.
assert(Prev:clock(dec_clock prior)<=clock prior)by(change(clock prior-1<=clock prior);lia).
destruct(IH Loop Bs Be Small ltac:(lia))as(Bp & Ep & Old).
destruct(YaQ YI Yd1(dec_clock prior))as(w & Price).
assert(Bi:FLOOKUP(globals(dec_clock prior))(strlit "bo")=Some(ValWord bo))by exact Bp.
destruct(Yjjv input ctxt s0 k(dec_clock prior)finish lower bo(be+n2w 32)%w w D M B U P Iter ltac:(lia)Bi Small Run Price)as(en & z & rv & Reach & Body & Input & Out).
pose proof(YaN _ _ _ _ Reach)as End;rewrite Run,Body in End;change(clock finish<=clock z)in End.
pose proof(path_mapped _ _ _ _ M Iter)as Mi.
assert(Ee:FLOOKUP(globals en)(strlit "be")=Some(ValWord be)).
{ rewrite(proj2(Yam _ _ environment_name_checked _ _ _ _(proj1 Mi) (eq_refl:keeps_key(strlit "be")YnH Yd1=true)Reach));exact Ep. }
pose proof(Frame _ _ _ _(Yn _ _ _ _ _ _ Iter Reach)Body ltac:(lia)Ee)as Keep.
split;[|split].
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "bo")YnH Yd1=true)_ _ Run);exact Bp.
- rewrite(Yao _ _ environment_name_checked(_,dec_clock prior) (proj1 Mi) (eq_refl:keeps_key(strlit "be")YnH Yd1=true)_ _ Run);exact Ep.
- rewrite(f_equal fst Out:memory finish=memory z),Keep,Input;exact Old.
Qed.

 
Theorem YeV2 input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->YaoV start lower ->
reached QG.entry_call start Yar en ->lower<=clock en ->
exists initial,reached QG.entry_call start(Seq YeU Ygg)initial /\
reached(Seq YeU Ygg)initial Yar en /\
FLOOKUP(globals en)(strlit "be")=FLOOKUP(globals initial)(strlit "be") /\
forall bo be,FLOOKUP(globals initial)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals initial)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo ->memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w.
Proof.
intros D start M B U P Frame Site Cut.
destruct(YlAR input ctxt s0 k en lower D M B U P Site Cut)as(iter & At & Inner & Be & Words).
destruct(Yks _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(Ybi6 start head M Loop)as(initial & j & Init & Past).
pose proof(YaH _ _ _ _ Inner)as Time.
assert(Visit:reached QG.entry_call start YeU initial)by(eapply reached_child;[exact Init|apply seq_left_run]).
assert(ToHead:reached(Seq YeU Ygg)initial YeU head).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(YakH _ _ _ Past)]. }
assert(Whole:reached(Seq YeU Ygg)initial Yar en).
{ eapply Yn;[|exact Inner]. eapply reached_child;[exact ToHead|exact Edge]. }
exists initial;split;[exact Init|split;[exact Whole|split]].
- exact(proj2(Yam _ _ environment_name_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Init)) (eq_refl:keeps_key(strlit "be")YnH(Seq YeU Ygg)=true)Whole)).
- intros bo be Bs Ee Small.
destruct(YiyU input ctxt s0 k initial head j lower bo be D M B U P Frame Visit Past Bs Ee Small ltac:(change(clock en<=clock head-1)in Time;lia))as(Bh & _ & Eh).
rewrite(Words bo _ Bh Small);exact Eh.
Qed.
End QGI.

Module QPD.
Import Base Classical.
Import words.
Import panSem panProps.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Open Scope N_scope.

Import finite_map.
Import string.
Import mlstring.
Import QVK Qxi.
Import Qn7 QGI Qah QgF.
Lemma Yb9Y {F}(s t:state 64 F)bs prop:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
YtS s bs prop ->YtS t bs prop.
Proof.
intros D B Mem Sep hp xs Bind Ready.
apply(Sep hp xs).
- clear Ready;induction Bind as[|row item rs items R Rest IH];constructor;[|exact IH].
destruct R as((Dom & Read) & Fields);split;[split|exact Fields].
+ now rewrite <-D.
+ unfold Yj in *;now rewrite <-Mem.
- intros r I;destruct(Ready r I)as(L & W & S & C).
split;[exact L|split;[exact W|split;[exact S|]]].
exact(Yfr t s hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl
(eq_sym D)(eq_sym B)(fun b len a _ _=>eq_sym(Mem a))).
Qed.

Lemma YkXY {F}(s t:state 64 F)bs bo arr:
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a=memory s a) ->
YpD s bs bo arr ->YpD t bs bo arr.
Proof.
intros D B Mem R;exact(Yb9Y s t bs _ D B Mem R).
Qed.
End QPD.

Module QqW.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly QgA QamY Qar Qa4 Qh6.
Import QzP QbJ Qn7 Qcg QJ.
Import Qei Qag Qcv QPD Qfo QdF Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yeq9 {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
YpD s bs(YE bs)arr ->Yk4 s bs bo.
Proof.
intros Lo Hi R hp items Bind Ready row In b n x k(-> & ->)Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YS,Yc5 in *;lia.
Qed.

Lemma YgON {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
YpD s bs(YE bs)arr ->YpD s bs bo arr.
Proof.
intros Lo Hi R hp items Bind Ready row In x k Seg.
pose proof(R hp items Bind Ready row In x k Seg)as A;unfold YS,Yc5 in *;lia.
Qed.

Lemma Ykye {F}(s:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
Yk4 s bs bo ->YpD s bs bo arr ->YpD s bs(YE bs)arr.
Proof.
intros Lo Hi E R hp items Bind Ready row In x k Seg.
pose proof(E hp items Bind Ready row In _ _ x k(conj eq_refl eq_refl)Seg)as A.
pose proof(R hp items Bind Ready row In x k Seg)as B.
assert(Pos:0<k).
{ destruct(Ready row In)as(_ & _ & St & _).
unfold YV,YJE,Ytq in Seg.
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];lia. }
unfold YS,Yc5 in *;lia.
Qed.

 
Theorem Ylur {F}(s t:state 64 F)bs bo arr:
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->
(YpD s bs(YE bs)arr ->YpD t bs(YE bs)arr) ->
Yk4 s bs bo ->YpD s bs bo arr ->
Yk4 t bs bo /\YpD t bs bo arr.
Proof.
intros Lo Hi Frame E R.
pose proof(Frame(Ykye s bs bo arr Lo Hi E R))as T.
exact(conj(Yeq9 t bs bo arr Lo Hi T)(YgON t bs bo arr Lo Hi T)).
Qed.

 
Lemma Ypa {F}(u v:state 64 F)bs property:
Yl v=Yl u ->YtS u bs property ->YtS v bs property.
Proof. intros E R;change(YtS(Yl v)bs property);rewrite E;exact R. Qed.

 



 
Definition YeL {F}(s:state 64 F)bs arr:=YpD s bs(YE bs)arr.




 



Definition name_in(names:list string)(f:mlstring):=existsb(fun k=>bool_decide(f=strlit k))names.




Definition row_readers:=name_in["htab_item";"u256_eq";"memeq"].



 






 



 
End QqW.

Module QaBk.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YbbO spec:List.In spec(block_rows++[YaC]) ->record_offset spec+8<=80.
Proof.
intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H.
Qed.

 
Lemma Ybnm {F}(s t:state 64 F)bs specs xs items:
(forall spec,List.In spec specs ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
List.Forall2(YaP t bs)specs xs ->List.Forall2(YaP s bs)specs items ->
forall q,List.In q xs ->exists i,List.In i items /\Yv i=Yv q.
Proof.
intros Same X;revert Same items;induction X as[|spec x specs' xs' Rx X IH];intros Same items Y q Inq;[contradiction|].
inversion Y as[|sp i sps items' Ri Y' E1 E2];subst.
destruct Inq as[<-|Inq].
- exists i;split;[left;reflexivity|].
destruct Rx as((_ & Gx) & _);destruct Ri as((_ & Gi) & _).
rewrite(Same spec(or_introl eq_refl))in Gx;rewrite Gx in Gi;injection Gi as E;exact(eq_sym E).
- destruct(IH(fun sp I=>Same sp(or_intror I))items' Y' q Inq)as(j & Ij & E);exists j;split;[right;exact Ij|exact E].
Qed.

 






 



 
End QaBk.

Module QaZ1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YczG {F}(s:state 64 F)hp owns(G:word 64->N->Prop)rows:
YcS s hp(fun b n=>owns b n \/G b n)rows <->YcS s hp owns rows /\(forall r,List.In r rows ->Yat G r).
Proof.
split.
- intros(Items & Pairs);split;[split;[|exact Pairs]|].
+ intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|intros b n c k O S;exact(A b n c k(or_introl O)S)].
+ intros r In b n c k Gb S;exact(proj2(Items r In)b n c k(or_intror Gb)S).
- intros((Items & Pairs) & Gap);split;[|exact Pairs].
intros r In;destruct(Items r In)as(Ready & A);split;[exact Ready|].
intros b n c k[O|Gb]S;[exact(A b n c k O S)|exact(Gap r In b n c k Gb S)].
Qed.

 
Theorem YkSf {F}(s t:state 64 F)hp owns(G:word 64->N->Prop)r rows key value ret:
Yay s hp r ->YcS s hp owns(r::rows) ->(forall q,List.In q(r::rows) ->Yat G q) ->
(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns rows b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\Yay t stop(Ydt r new) /\
YcS t stop owns(Ydt r new::rows) /\(forall q,List.In q(Ydt r new::rows) ->Yat G q) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Ready Grp Gap Different Bounds GBounds Query Fit H Ah Hi M T K V Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Grp':YcS s hp owns'(r::rows))by exact(proj2(YczG s hp owns G _)(conj Grp Gap)).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
assert(Query':forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns' rows b n /\YA b n cell).
{ intros cell Q;destruct(Query cell Q)as(b & n & Os & C);exists b,n;split;[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C]. }
destruct(YcUu s t hp owns' r rows key value ret Ready Grp' Different Bounds' Query' Fit H Ah Hi M T K V Run)
as(stop & new & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(YczG t stop owns G _)Grp2)as(G1 & G2).
exists stop,new;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n a Os C;apply(Frame b n a);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem Yd3r {F}(initial start t:state 64 F)hp owns(G:word 64->N->Prop)dst rows src rv:
mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)start ->
Ya start(strlit "src")(Yv src) ->Ya start(strlit "dst")(Yv dst) ->
List.In src rows ->Yas src=Yas dst ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->(forall b n,G b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yay start hp dst ->
YcS start hp owns(dst::rows) ->(forall q,List.In q(dst::rows) ->Yat G q) ->
evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
exists h a,Yo t h /\aligned 3 h /\w2n hp<=w2n h<=w2n Yy /\
(Ydt dst a=dst \/w2n hp<=w2n(array_keys a)) /\Yay t h(Ydt dst a) /\
YcS t h owns(Ydt dst a::rows) /\(forall q,List.In q(Ydt dst a::rows) ->Yat G q) /\
forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory start x.
Proof.
intros M Root Src Dst Peer Width Unique Bounds GBounds H Ah Hi Ready Grp Gap Run.
set(owns':=fun b n=>owns b n \/G b n).
assert(Bounds':forall b n,owns' b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(intros b n[O|Gb];[exact(Bounds b n O)|exact(GBounds b n Gb)]).
destruct(Ydj2 initial start hp owns' dst rows src M Root Src Dst Peer Width Unique Bounds' t rv H Ah Hi Ready
(proj2(YczG start hp owns G _)(conj Grp Gap))Run)
as(h & a & Ht & At & Range & Origin & Rd & Grp2 & Frame).
destruct(proj1(YczG t h owns G _)Grp2)as(G1 & G2).
exists h,a;split;[exact Ht|split;[exact At|split;[exact Range|split;[exact Origin|split;[exact Rd|split;[exact G1|split;[exact G2|]]]]]]].
intros b n x Os C;apply(Frame b n x);[destruct Os as[O|(q & In & S)];[left;exact(or_introl O)|right;exists q;auto]|exact C].
Qed.

 
Theorem YkWF {F}(s0 t:state 64 F)stop owns bs arr items members:
let G:=fun(b:word 64)(n:N)=>b=YE bs /\n=Yc5(YE bs)arr in
(forall spec,List.In spec(block_rows++[YaC]) ->Yj t bs(record_offset spec)=Yj s0 bs(record_offset spec)) ->
List.Forall2(YaP s0 bs)(block_rows++[YaC])items ->
(forall i,List.In i items ->exists m,List.In m members /\Yv m=Yv i) ->
YcS t stop owns members ->(forall q,List.In q members ->Yat G q) ->
YeL t bs arr.
Proof.
intros G Same Bind0 Cover Grp Gap hp' xs BindT ReadyT q Inq c k Seg.
destruct(Ybnm s0 t bs _ xs items Same BindT Bind0 q Inq)as(i & Ii & Ai).
destruct(Cover i Ii)as(m & Im & Am).
assert(Eq:q=m).
{ apply(Ya6 t hp' stop q m(YaO t hp' q(ReadyT q Inq))(proj1(proj1 Grp m Im)));congruence. }
subst q;exact(Gap m Im _ _ c k(conj eq_refl eq_refl)Seg).
Qed.

Import Qbe QPD QqW.



 



 
End QaZ1.

Module QtA.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Definition YBh(bs arr:word 64)(b:word 64)(n:N):Prop:=b=YE bs /\ n=Yc5(YE bs)arr.
Definition Yd2X f:=negb(existsb(fun k=>bool_decide(f=strlit k))["state_init";"state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";
"process_general_purpose_requests";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"main"]).
Example union_keeps_records:
forallb(Qah.entry_ok(strlit "ts")Yd2X)(functions guestAst)=true /\
keeps_key(strlit "ts")Yd2X union_body=true /\keeps_key(strlit "bs")Ydm union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YBv spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros H;repeat(destruct H as[<-|H];[vm_compute;intro X;discriminate X|]);destruct H. Qed.

 
Definition Yhn {F}(s:state 64 F)hp owns bs ts arr old others:=
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\
(forall spec,List.In spec tx_rows ->exists q,List.In q others /\YaP s ts spec q) /\
(forall r,List.In r old ->Yay s hp r) /\
YcS s hp owns(old++others) /\List.NoDup(map Yv(old++others)) /\
(forall q,List.In q(old++others) ->Yat(YBh bs arr)q) /\
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128 /\w2n arr+128<=w2n hp /\
owns bs 80 /\owns ts 72.

Definition Yg0r(x y:table_instance):=Qar.Yv x=Qar.Yv y /\Yas x=Yas y /\Qar.table_stride x=Qar.table_stride y.
Lemma YaZ9 {F}(s t:state 64 F)base specs xs ys:
(forall spec,List.In spec specs ->memaddrs t(base+n2w(record_offset spec))%w=memaddrs s(base+n2w(record_offset spec))%w /\
Yj t base(record_offset spec)=Yj s base(record_offset spec)) ->
List.Forall2(YaP s base)specs xs ->List.Forall2 Yg0r xs ys ->List.Forall2(YaP t base)specs ys.
Proof.
intros Same X;revert ys Same;induction X as[|spec x specs' xs' Rx X IH];intros ys Same Y;inversion Y as[|x' y xs'' ys' Sh Y' E1 E2];subst;constructor.
- destruct(Same spec(or_introl eq_refl))as(D & G);destruct Rx as((Dx & Gx) & Bx & Sx);destruct Sh as(A & B & C).
split;[split;[rewrite D;exact Dx|rewrite G,<-A;exact Gx]|split;[rewrite <-B;exact Bx|rewrite <-C;exact Sx]].
- exact(IH ys'(fun sp I=>Same sp(or_intror I))Y').
Qed.
Lemma Ybyt l:List.Forall2 Yg0r l l.
Proof. induction l;constructor;[repeat split|exact IHl]. Qed.

Theorem Ybav {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
Yhn s hp owns bs ts arr old others ->evaluate(YAH off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\Yhn t h owns bs ts arr old' others.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT)Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ybg s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(Yavf s t off bs ts(Yv src)(Yv dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst).
{ change(Yay(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yat(YBh bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yas src=Yas dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,YBh bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc5;lia. }
destruct(Yd3r initial en fin hp owns(YBh bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YN _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yao _ _(proj1 union_keeps_records)(union_body,en)(YN _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++Ydt dst a::post).
assert(InEq2:forall x,List.In x(Ydt dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
exists h,old';split;[lia|].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YaZ9 s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YbbO spec I)].
- unfold old';apply List.Forall2_app;[apply Ybyt|constructor;[repeat split|apply Ybyt]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yj in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YBv spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(Yay(Yl t)h(Ydt dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:Yay s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(Yfr s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(Yaf5 t h owns _ _ InEq2);exact(YWJ fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Definition YaNZ:=[seq_second;seq_second;seq_second;seq_second;seq_second].

Lemma YKj {F}(initial s u:state 64 F)off tail(r:prog 64):
reached QG.entry_call initial(Seq(YAH off)tail)s ->child_run(Seq(YAH off)tail)s r u ->
r=tail ->tail<>YAH off ->reached QG.entry_call initial(YAH off)s /\evaluate(YAH off,s)=(None,u).
Proof.
intros At E -> Ne;split;[eapply reached_child;[exact At|apply seq_left_run]|].
inversion E;subst;first[assumption|exfalso;apply Ne;congruence|exfalso;apply Ne;reflexivity].
Qed.

 
Theorem YlzA {F}(initial x y:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->
exists h old',w2n hp<=w2n h /\Yhn y h owns bs ts arr old' others.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(Ybav initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(Ybav initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(Ybav initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(Ybav initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(Ybav initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
exists h5,o5;split;[lia|exact T5].
Qed.

Import Qei Qwe QaB QaC Qfo Qac QcE.
 
Definition YbdA(p:prog 64):prog 64:=match p with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition storage_seq:=YbdA(YbdA(YbdA(YbdA Yv7))).
Definition storage_loop:prog 64:=match storage_seq with Seq w _=>w|_=>panLang.Skip end.
Definition YhbK:prog 64:=match storage_seq with Seq _ r=>r|_=>panLang.Skip end.
Definition storage_body:prog 64:=match storage_loop with While _ b=>b|_=>panLang.Skip end.
Definition storage_guard:exp 64:=match storage_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Example storage_shapes:
(exists k e q,Yv7=Dec k One e q /\(exists k2 e2 q2,q=Dec k2 One e2 q2 /\(exists k3 e3 q3,q2=Dec k3 One e3 q3 /\
(exists k4 e4,q3=Dec k4 One e4 storage_seq)))) /\
storage_seq=Seq storage_loop YhbK /\storage_loop=While storage_guard storage_body /\
YhbK=panLang.Return(panLang.Const(n2w 0)).
Proof. vm_compute;repeat split;repeat eexists;reflexivity. Qed.

 
Theorem Ylmw {F}(root:prog 64)(start y z:state 64 F)(P:state 64 F->Prop)ret:
code start=Yi ->reached root start Yv7 y ->
YEH root start P storage_body ->P(Yl y) ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->P(Yl z).
Proof.
intros C R Body Py Run.
destruct storage_shapes as((k1 & e1 & q1 & S1 & k2 & e2 & q2 & S2 & k3 & e3 & q3 & S3 & k4 & e4 & S4) & Sq & Sl & Se).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & _ & _ & R1 & E1 & ->).
rewrite S2 in R1,E1.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & _ & _ & R2 & E2 & ->).
rewrite S3 in R2,E2.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
rewrite S4 in R3,E3.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop(set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))
by(eapply reached_child;[exact R4|apply seq_left_run]).
pose proof(YaII root start P storage_guard storage_body Body)as LoopFrame;rewrite <-Sl in LoopFrame.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,set_var k4 v4(set_var k3 v3(set_var k2 v2(set_var k1 v1 y)))))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P(Yl u));exact(LoopFrame _ _ _ RL Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ RL Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Import Qs5 QbH.
 
Definition YdF2(others:list table_instance)(v:word 64):=exists q,List.In q others /\Qar.Yv q=v.
Definition Ylmc {F} owns bs ts arr(s:state 64 F):=exists h old others,Yhn s h owns bs ts arr old others /\
(exists bouter,Yj s bs 32=panSem.Word bouter /\Ywi s bouter(YdF2 others)) /\
(exists outer,Yj s ts 32=panSem.Word outer /\Ywi s outer(YdF2 others)).

 
Definition YhbN {F} owns bs ts arr(s:state 64 F):=exists x,Yl x=Yl s /\Ylmc owns bs ts arr x.

Lemma Yhil {F}(s:state 64 F)h owns bs ts arr old others:
Yhn s h owns bs ts arr old others ->YeL s bs arr.
Proof.
intros(_ & _ & _ & _ & _ & Bind & _ & _ & Grp & _ & Gap & _).
apply(YkWF s s h owns bs arr old(old++others)(fun _ _=>eq_refl)Bind).
- intros i I;exists i;split;[apply List.in_or_app;left;exact I|reflexivity].
- exact Grp.
- exact Gap.
Qed.

 
Theorem merge_rows {F}(initial x y z:state 64 F)hp owns bs ts arr old others ret:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->
(forall h old' others',Yhn y h owns bs ts arr old' others' ->
(exists bouter,Yj y bs 32=panSem.Word bouter /\Ywi y bouter(YdF2 others')) /\
(exists outer,Yj y ts 32=panSem.Word outer /\Ywi y outer(YdF2 others'))) ->
YEH(Yh guestFn_merge_tx_into_block)x(YhbN owns bs ts arr)storage_body ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->YeL z bs arr.
Proof.
intros M At Route T0 Seed Iter Run.
destruct(YlzA initial x y hp owns bs ts arr old others M At Route T0)as(h & old' & _ & Ty).
assert(Iy:YhbN owns bs ts arr(Yl y)).
{ exists y;split;[reflexivity|exists h,old',others;split;[exact Ty|exact(Seed h old' others Ty)]]. }
pose proof(Ylmw _ x y z _ ret(YN _ _(proj1 M)_ _ At)(Yd3 _ _ _ _ _ Route)Iter Iy Run)as(w & Fw & h' & o & ot & Tw & _).
apply(Ypa w z bs _(eq_sym Fw)).
exact(Yhil w h' owns bs ts arr o ot Tw).
Qed.
End QtA.

Module QaAk.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import QaA4 Qayn QayO QNs QhO.
Import QXn QaBB QfG.
Theorem Yc8g {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YZ u bs tx msg fence first owns ->YxM u bs pl rows n bo arr tx log buf pivot dir floor packet bytes ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
(forall cell,104<=w2n cell ->w2n cell+8<=floor ->memory z cell=memory u cell) /\ YnK u z tx.
Proof.
intros M Base Root Target Look Build Scan At Run Tables Cat Rx Capture Retained.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ysj));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(Y83 x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
assert(Keep:forall cell,((104<=w2n cell /\w2n cell+8<=floor) \/Yfl0 u tx cell) ->memory z cell=memory u cell).
{ intros cell Choice;refine(YiXJ start en b u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Names Look Build Here Run Tables _ Operand).
destruct Choice as[(Low & End)|Header];[exact(YgyB u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Low End)|exact(Yj08 u bs pl rows n bo arr tx log buf pivot dir floor packet bytes cell Cat Header)]. }
split;[intros cell Low End;apply Keep;auto|split].
- unfold Yj;apply Keep;right;left;reflexivity.
- intros aw off0 off Occ;unfold Yj;apply Keep;right;right;exists aw,off;auto.
Qed.
End QaAk.

Module QaAA.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Definition Yd7Q:=map strlit["idx_start_account";"get_code"].
Definition account_scan_writer f:=Yvy Yd7Q f || Yvy(map fst Ysj)f.
Example checked_account_scan_writers:checked_frame_control(fun _=>false)(fun f=>Yvy scan_readers f ||account_scan_writer f)Ydw=true.
Proof. vm_compute;reflexivity. Qed.
End QaAA.

Module QaMT.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import QaA4 Qayn QayO QNs QhO.
Import QXn QaBB QfG.
Import Qfn QaiC Qes QqU QavM QbM Qazl Qah QhW QhX QmF Qd2.
Theorem Yg2h {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->YbA u msg ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
YbA z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ysj));apply in_map_iff;exists(f,cmd);auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(Y83 x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
destruct Init as(_ & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Tables as(h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-.
pose proof(Yale u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia)Addr)
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Key:keeps_key(Yae false)Y9v cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->Ybb u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yb02 u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow)Name(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(YaiY u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End QaMT.

Module Q9f.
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
Import QaIn Qagv Qk2.
Import Qfn.
Lemma Ynm {F}(s t:state 64 F)msg:
Yl t=Yl s ->YbA s msg ->YbA t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,Yay t h r ->Yay s h r).
{ intros h r(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr t s h h _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:Yo s hp)by(change(Yo(Yl s)hp);rewrite <-Frame;exact H).
assert(G:FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)))by(change(FLOOKUP(globals(Yl s))(Yae false)=Some(ValWord(Yv ix)));rewrite <-Frame;exact N).
destruct(S hp ix B G(To _ _ R)b k Seg)as(M & A);split;[exact M|].
intros warm r p len Bind I(L & W & Wide & Live)Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(YaP(Yl s)msg)message_access_rows warm);rewrite <-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ylh t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl _ _ _);
[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Q9f.

Module Qix.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QhX.

Definition YdB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YzA->Prop):=
YZ s bs tx msg fence first owns /\YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(Ycr parts records zones packet bytes /\YzQ s hp parts records zones msg) /\extra hp parts records zones).
Lemma Yd7 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qix.

Module QSr.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Theorem YaDG {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QSr.

Module QIq.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import Qix.
Definition Ywj {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):=
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>forall b len,Yea s hp dir parts records zones b len ->X b len:Prop).
Lemma Yicn {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop)hp:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yo s hp ->
(forall parts records zones,YcF s hp dir parts records zones ->
forall b len,Yea s hp dir parts records zones b len ->X b len) ->
Ywj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T & h & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & Heat & IX)Ptr Cover.
unfold Yo in A,Ptr;rewrite Ptr in A;injection A as <-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.

Theorem Ycyu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):
mapped s ->Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
Yje s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b n,YV ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YA b n a ->memory t a=memory s a) ->
Ywj t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet & Heat).
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,YhQ bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]]W;apply Read;unfold YhQ;tauto. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcF t top dir parts records zones).
{ eapply(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a(DirCover b k Piece)Word). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t top r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg)Word). }
assert(HeatT:YzQ t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(YvN s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a(DirCover b0 k Q)C).
Qed.
End QIq.

Module Qarr.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.
Import QaO QXn QaiC Qfn.
Theorem YbyC {F}(s t:state 64 F)bs tx msg fence first owns X:
YZ s bs tx msg fence first owns ->Yje s bs tx msg owns X ->
(forall b n a,X b n ->YA b n a ->memory t a=memory s a) ->YnK s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & Block & Rows & Warm & Group & _)Cover Keep.
assert(Read:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b & n & O & W);exact(Keep b n a O W). }
split;[unfold Yj;apply Read;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybg s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(Yj s tx 16=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
pose proof(Ycu s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold Yj;apply Read;right;right;right;exists q,(Yv q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Ybxp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->Yo s hp ->w2n hp<=w2n top ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->Yje s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b n,YV ix b n ->X b n) ->
(forall b n a,X b n ->YA b n a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns(Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Rest)S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Read:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b & k & O & W);exact(Keep b k a O W). }
refine(Yb02 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _(or_intror I))(conj Seg W)).
Qed.
End Qarr.

Module QchZ.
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
Import Qy2 Qfv Qbb.
Theorem YhL0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in
List.In spec(block_rows++[YaC]) ->Yj s bs(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->
YZ s bs tx msg fence first owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YnK s t tx /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(Ypw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct(Ybg s bs _ _ spec Old InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(YjU s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(YeZ _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(Ybg s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(Yj s tx 16=Word(Yv r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yv q<>Yv r).
{ intro E;rewrite Eq in Unique;repeat rewrite <-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fs++ws))(Yv q)Unique).
rewrite <-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:YV r(Yv r)88)by(left;auto).
destruct(Ycu s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold Yj;eapply(YjU s t hp q key val rv Ready H Max M T K V Run(Yv r)88 _ Low Len Hi(proj1(YeZ _ _)Apart _ _ Seg)).
unfold YA;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QchZ.

Module Qvv.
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
Import QchZ QXn.
Definition Yfx(owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=
lo<=w2n a /\88<=w2n a /\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k /\YA b k a.
Definition Ymn {F}(s t:state 64 F)tx(wanted:word 64->Prop):=
YnK s t tx /\forall a,wanted a ->memory t a=memory s a.
Lemma YF3 {F}(s t:state 64 F)tx wanted:
Yl t=Yl s ->Ymn s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>Yj z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>Yj z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma YuP {F}(s u t:state 64 F)tx wanted:
Ymn s u tx wanted ->Ymn u t tx wanted ->Ymn s t tx wanted.
Proof.
intros((A & B) & W)((C & D) & V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End Qvv.

Module QaA5.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Theorem YdZs {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ygz s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YS b n buf 64) ->YCY s hp buf X ->
YZ s bs tx msg fence first region ->Yje s bs tx msg region X ->
evaluate(Ygz,s)=(Some(panSem.Return ret),t) ->
YaHM hp buf X t /\YZ t bs tx msg fence first region /\Yb0 X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:YaHM hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(YdEm initial Ygz s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)
as(Final & Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top & P & A & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);pose proof(YN _ _(proj1 M)_ _ Root)as C.
refine(YaDG s t bs tx msg fence first hp top region Tables H P A Grow
(Yao _ _(proj1 QeY.block_pointer_after_init)(Ygz,s)C(proj1 storage_alloc_globals)_ _ Run)
(Yao _ _(proj1 message_transaction_pointer)(Ygz,s)C(proj2 storage_alloc_globals)_ _ Run)D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b & n & O & W);exact(Words b n a O W).
Qed.
End QaA5.

Module QaBD.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k YL2)(functions guestAst) &&keeps_key k YL2 Ygz)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
End QaBD.

Module QaCj.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
End QaCj.

Module Qbdi.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qagu QaX Qakc QnS QNM Qar.
End Qbdi.

Module QcXI.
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
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QUC QnP QNM QaIe QcD QHy QWX Qjo QbT Qxe QrJ.
Import Q23 QaNi.
Theorem YlnK {F}(s t:state 64 F)hp R out l idx frame ret:
Y4x s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->
YcEQ s t 40 frame ret.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit)Rl M L I W Apart Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as(Vec & Used & Slots & Width & Before & Header & Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb & Lw & Lh);destruct(Below data(slots*40)Rd)as(Db & Dw & Dh).
apply(YcJ3 s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old & Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite Yq in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcXI.

Module QdpI.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qagu QaX Qakc QnS QNM Qar.
Import Qa6K QbF9 QaL Q23 Qax Qjb QdF QbN Qs5 QaNi QXN Qti QaI.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
Local Definition tail_member f:=existsb(fun k=>bool_decide(k=f))tail_names.
End QdpI.

Module QaNk.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qagu QaX Qakc QnS QNM Qar.
Import Qa6K QbF9 QaL Q23 Qax Qjb QdF QbN Qs5 QaNi QXN Qti QaI.
Import QcG Qct QcI Qdg Qd8 Qlf QcXI QdpI QUC Qmy QdJ QaG QrJ Qajq.
Local Definition YjL6(p:prog 64):=match p with
|DecCall l One f[Const w]_=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks: YBT after_ensure=true /\
forallb(YaE YjL6 Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaNk.

Module QaEA.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import QaCj Qbdi QaNk QiI Qxe QdJ QxM QaL QnS Qar Qah.
Definition YlUW {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA):heap_assertion.
Proof.
set(read:=fun a=>exists b n,Yea s hp tab parts records zones b n /\YA b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End QaEA.

Module QcFm.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



Import Q6e.
Import QnP.
Open Scope N_scope.
Theorem Yhcf {F} X(s0 s t:state 64 F)rows heap R out rv:
Yfd X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,w2n heap+24<=w2n data /\rv=ValWord heap /\w2n heap<=w2n hp /\Yfd X s0 t hp rows(Y8f R heap data)out /\
Y8f R heap data heap 24 /\(forall b len,R b len ->Y8f R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit)M Floor Esz Cap Run.
destruct(YhsK X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(YeeO s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia)ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt Yy)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(Ygrn R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(Ya9n s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(YavT s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite Ya4L by hcw In;cbn in In;lia|exact Run].
Qed.
End QcFm.

Module QdpJ.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM QhU QdK QaS Qoi QrC.



Import Q6e.
Import QnP QaaM Qli QcFm Qmy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YlmJ {F} X(s0 s u:state 64 F)rows rec0 r heap R out key base len:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,YV r c k ->YS base len c k) ->
evaluate(Ycek,s)=(None,u) ->
exists stop R1 r1,(forall a,YA base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\Yv r1=tab /\Yfd X s0 u stop(Y1V rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold Ycek in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqM _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:Yfd X s0 en1 heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
destruct(Yhcf X s0 en1 u4 rows heap R out val Ie Me(YfkQ X s0 _ _ _ _ _ Inv)eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:Yfd X s0 w hp rows(Y8f R heap data)out)by(apply(YrS X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yrf by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yrf by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply YD1).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yrf by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,YA base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_ & _ & _ & _ & _ & P & _ & Hi).
exact(YavT en1 u4 heap _ a Me P Hi ltac:(unfold YA in C;lia)Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YaKO in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:Yfd X s0 en2 hp rows(Y8f R heap data)out)by(apply(YrS X s0 w);[reflexivity|exact Iw]).
destruct(YhsG X s0 en2 z hp rows(Y8f R heap data)out rec0 r key heap v Ie2 H0(YdSi _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(Y8f R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_ & _ & _ & _ & _ & P & _ & Hi).
destruct(proj1(proj1(proj1 Ie2))rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
apply(YjU en2 z hp r key heap v(proj1 Ready)P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(YeZ(fun c k=>c=base /\k=len)r));[intros c k x n[-> ->]In;exact(Diff x n In)|auto].
- split;[intros b k[Old|[[-> _]|[-> _]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+ apply(YrS X s0 z);[reflexivity|exact Inv2].
+ exact Lw.
+ exact Ow.
Qed.
End QdpJ.

Module QdpK.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA Qbd.
Import QbF9 QUC QcXI QnP.
Theorem YhcQ {F}(s t:state 64 F)hp R out l idx frame payload ret:
Y4x s hp R out ->R l 24 ->mapped s ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & body & ls & rt & slot & z & fin & Args & Look & Enter & Push & Post & Write & End & _).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in * end.
assert(Ie:Y4x en hp R out)by exact Inv.
destruct(YlnK en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr & -> & Fit & Keeps).
destruct(Keeps a Own)as(Away & Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(YcCR _ fin ptr(strlit "new_value")payload ret(YaS _ _ _)_ Ty Fit Write a Away).
Unshelve. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdpK.

Module QcXJ.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import QNM Qmy QhU QdK QaS Qoi QrC.



Import Q6e.
Import QnP QaaM Qli QdpJ QdpK Qakc QbF9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ylms {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx nv ret base len a:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yoi tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(Qar.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->YA base len a ->
(forall c k,YV r c k ->YS base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(YSR,s)=(Some(panSem.Return ret),z) ->
memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold YA in Cell;lia).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:Yl s2=Yl s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yrf by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YD1).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite Yrf by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaB Ycei YcF3 _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold Ycei in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QXE.loc]in Choice.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(YlmJ X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)
as(stop1 & R1 & r1 & Kept & Fresh & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+ refine(YhcQ u3 u2 stop1 R1 out heap idx(Yij a(memory s a))nv ret(proj2 I3)Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+ rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).

-  
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:Ywi en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(YaCd en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YQM en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(YrS X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply YD1).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yrf,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yrf,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(YhcQ s3 u2 heap R out x idx(Yij a(memory s a))nv ret(proj2 I3)Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End QcXJ.

Module Qbet.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qagu QaX Qakc QnS QNM Qar.
Import QcXJ.
Theorem Yhbk {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:
mapped s ->Yfd X s0 s hp rows R out ->rows ad r ->Ya s(strlit "ad")ad ->
Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,Yct slot 32 a ->exists b n,X b n /\YA b n a) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->YA base len a ->
(forall c k,YV r c k ->YS base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0071.QXE.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(Yv r)))s)in *.
assert(Iu:Yfd X s0 u hp rows R out)by exact(YrS X s0 s u hp rows R out eq_refl Inv).
assert(T:Ya u(strlit "t")(Yv r))by(unfold u,Ya;apply YD1).
assert(K:Ya u(strlit "slot")slot)by(unfold u,Ya;rewrite Yrf by discriminate;exact Slot).
assert(I:Ya u(strlit "idx")idx)by(unfold u,Ya;rewrite Yrf by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite Yrf by discriminate;exact Value).
pose proof(YfkO X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(Ylms X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qbet.

Module QbhV.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import QaCj Qbdi QaNk QiI Qxe QdJ QxM QaL QnS Qar Qah.
Import QaEA Qbet.
End QbhV.

Module QdpL.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qab QzI QaWJ QaVZ QG QbT Qaq.
Import QmA.
Import Qxe Qc4 Qagt Qa4a Qx1 Qnd.
Import QgC.
Import QcEL.
Theorem YiJ5 {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3h s ->
Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
Ym3 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached Y3h s YVS caller ->Ya caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->
evaluate(Y3h,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun _ p=>Y69 records ad p) /\account_list_catalog t hp(YoK segments ad end_fields)(Y69 records ad)(Yazz zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y43 s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeqV s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(YeUb caller fin rv(proj1 Mc)Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yam _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Yesi s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Yf1L caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(YaF2 s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YA in Cell;specialize(Bounds b len Own);lia. }
pose proof(YfAj caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Ym3 caller stop accounts 20 24(YoK segments ad stop)(fun _ p=>Y69 records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(YbRF caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,YoK segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeT3 caller fin ad stop accounts key rv(fun _ p=>Y69 records ad p) (YoK segments ad stop)Mc Hc
(Yd7I start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:Y43 caller t(YoK segments ad stop)).
{ intros b len x Own Cell;change(memory(Yl t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(YeAm l1 l2 l3 d1 d2 d3);split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24(YoK segments ad stop)(fun _ p=>Y69 records ad p));rewrite Exit;exact Next|split].
- eapply YaF2;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+ exists l1;split.
* unfold Yj;rewrite(Final ad(w2n stop-w2n ad)_(or_intror(conj eq_refl eq_refl)))by(unfold YA;rewrite Yq by(pose proof(w2n_lt tab1);lia);lia).
destruct(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_ & _ & Bal & _);exact(proj1(proj2(proj1 Bal))).
* intros[]b len[[-> _]|[-> _]];lia.
+ intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YA in Cell;lia.
Qed.
End QdpL.

Module QdpM.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import QgC.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ym3 s hp tab size stride segments owns ->Ym3 t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QcEJ QmA.
Import Qxe Qc4 Qa4a Qagt QcEL.
Import QdpL Qa8e.
Theorem YhAR {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YUw s ->
Yo s ad ->sourceBase<=w2n ad<=w2n Yy ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->
Ym3 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(YUw,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun _ p=>Y69 records ad p) /\account_list_catalog t hp(YoK segments ad end_fields)(Y69 records ad)(Yazz zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,Yj t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\Y43 s t segments.
Proof.
intros M B Enter H(Low & High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yd7l s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply YaF2;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(YiJ5 start entry fin ad tab1 accounts rv segments records zones M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(Yd7H F entry caller(proj1 Me)Here),Ke in K;injection K as <-;exact(conj Fit Query))Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & (l & Offset & FloorList) & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24(YoK segments ad end_fields)(fun _ p=>Y69 records ad p));rewrite Exit;exact Next|split].
- eapply YaF2;[exact Lists|lia| |auto|].
+ intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(Yl t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+ exists l;split;[change(Yj(Yl t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+ intros b len a OldSeg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End QdpM.

Module QaHs.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QgC.
Import QdpM QbaN.
Definition Ycwq {F}(s:state 64 F)ptr records zones(rs:word 64->Prop)(zs:YzA):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,YJH rs zs b len ->
YJH records zones b len \/exists l,Yj s ptr 16=Word l /\w2n l<=w2n b.
Theorem YiBH {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ym3 s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',Yo t next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
Ym3 t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\YoA hp segments records zones more records' zones' /\Ycwq t ptr records zones records' zones' /\Y43 s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YbbZ s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout & Values).
pose proof(Yd1j s hp accounts 20 24 Ms Layout)as Base.
pose proof(YbU9 s accounts hp Ms Layout)as Low.
destruct(YcGw s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply Y0Z|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Ym3 entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Ym3(Yl entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(YhAR start entry fin hp accounts key(ValWord ptr)segments records zones M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & (l & Slot & ListBase) & Kept).
injection Result as Eq;subst ptr.
exists next,(YoK segments hp end_fields),(Y69 records hp),(Yazz zones hp fresh);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(Ym3(Yl t)next accounts 20 24(YoK segments hp end_fields)(fun _ p=>Y69 records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply YgQp;exact NewRange]]|]]. split.
-- split;[intros p[->|Old];tauto|].
intros b len(p & kind & A & Z);unfold Yazz in Z;destruct(decide(p=hp))as[->|N].
++ right;exists l;split;[change(Yj(Yl t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++ left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QaHs.

Module QaIK.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QbaN.
Import QgC.
Import QaHs.
Theorem Ydl4 {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\rs ptr /\
(forall b len,segments b len ->more b len) /\Y43 s t segments /\YoA hp segments records zones more rs zs /\Ycwq t ptr records zones rs zs /\YcF t stop tab more rs zs.
Proof.
intros M Base Enter(H & Name & Floor & Bounds & Index & Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YbbZ s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout & _).
pose proof(YbU9 s tab hp Ms Layout)as Low.
destruct(YiBH start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Private & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End QaIK.

Module Qbf0.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import Qar QY QaIK QaHs.
End Qbf0.

Module QdpN.
Import Base Classical.
Import words.
Import panSem.
Import Qc4 QgC QmA Qxe QdJ Qaq QY.
Open Scope N_scope.

Definition Ykhx {F}(s:state 64 F)(records:word 64->Prop)(b:word 64)len:=
(records b /\len=40) \/exists ad kind,records ad /\Yj s ad(Yvm kind)=Word b /\len=24.

Theorem Ykhw {F}(t:state 64 F)hp top tab parts records zones more rs zs(c:word 64)k:
YoA hp parts records zones more rs zs ->YcF t top tab more rs zs ->
w2n c+k<=w2n hp ->(forall ad,records ad ->YS ad 40 c k) ->
(forall b len,YJH records zones b len ->YS b len c k) ->
forall b len,Ykhx t rs b len ->YS b len c k.
Proof.
intros(_ & GrowRecords & GrowZones) (_ & _ & _ & _ & _ & Lists)Below Recs Zones b len[(R & ->)|(ad & kind & R & Slot & ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(Ya2Q t top more rs zs ad kind b Lists R Slot)as(base & n & Region & Start & End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End QdpN.

Module QAQ.
Import Base Classical.
Import words.
Import panSem.
Import QzT Quo QaI Qc9 QfJ Qe2 Qaq Qh6 Qad Qae QU Qco QfL Qds QY.
Open Scope N_scope.

Theorem YIf {F}(s:state 64 F)hp tab P vals parts b n c k:
YYY s hp tab P vals ->YRO s hp tab 20 24 parts b n ->
P c k ->YS b n c k.
Proof.
intros Ac(ks & ns & ord & pos & cap & Layout & Limit & Min & Count & _ & Piece)Owned.
assert(Use:forall keys nodes order p capacity,YdP s tab keys nodes order p 20 24 capacity ->
Yj s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->
Yvl P tab 24 keys nodes order capacity ->YS b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Other as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite Keys in Keys';injection Keys' as <-;rewrite Nodes in Nodes';injection Nodes' as <-;rewrite Order in Order';injection Order' as <-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T & K & N' & O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold YS in *;tauto. }
destruct Ac as[(keys & nodes & order & half & Ly & Head & _ & _ & _ & _ & _ & End & Sep)|
((keys & nodes & order & half & p & next & Sep & ((Ly & Head) & _) & _ & _ & _ & _ & _ & _ & End) & _)].
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
- exact(Use _ _ _ _ _ Ly(proj2(Head 80(n2w(2*half))ltac:(auto)))End Sep).
Qed.

Import QpL Qar Qxe QdJ.
Theorem YhbH {F}(s:state 64 F)hp tab registry R X parts records zones rec r:
YiX s hp tab registry R X ->registry rec r ->
(forall b len,(records b /\len=40 \/exists ad kind,records ad /\Yj s ad(Yvm kind)=Word b /\len=24) ->
(forall c k,YV r c k ->YS b len c k) /\(forall c k,R c k ->YS b len c k)) ->
forall b len,Yea s hp tab parts records zones b len ->
(forall c k,YV r c k ->YS b len c k) /\(forall c k,R c k ->YS b len c k).
Proof.
intros(_ & _ & Accounts)Row Other b len[Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(YIf s hp tab(Yuv registry R X)(YE3 registry)parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End QAQ.

Module QvM.
Import Base Classical.
Import words.
Import panSem.
Import Qc4 QgC QmA Qxe QdJ Qaq QY QaHs QdpN Qar QnP QAQ QpL QNM Qcd QeE Qjo.

Open Scope N_scope.
Definition YkA(registry:word 64->table_instance->Prop) (R:word 64->N->Prop)records zones:=
forall c k,R c k \/(exists p r,registry p r /\YV r c k) ->
(forall ad,records ad ->YS ad 40 c k) /\forall b len,YJH records zones b len ->YS b len c k.

Theorem YiBK {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:
Yfd X origin s hp rows R out ->YcF s hp tab parts records zones ->
YiX u h tab nextrows R X ->nextrows ptr r ->YcF u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp /\Yj u ptr 16=Word l /\forall c k,YV r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
YoA hp parts records zones more rs zs ->Ycwq u ptr records zones rs zs ->
YkA rows R records zones ->forall b len,Yea u h tab more rs zs b len ->
(forall c k,YV r c k ->YS b len c k) /\(forall c k,R c k ->YS b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow(Created & NewZones)Apart.
refine(YhbH u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q /\YV q c k) ->YS b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec & Zones).
exact(Ykhw u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l & -> & Offset & Extent)].
+ apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(YAV s hp r c k Ready Seg))).
+ destruct(Extent c k Seg)as(Low & High);destruct Cat as(_ & _ & _ & Bounds & _ & Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member & ->)|(ad & kind & Member & Slot & ->)].
* destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v & n & O & Start & End);specialize(Bounds v n O);left;lia.
* destruct(Ya2Q u h more rs zs ad kind b(proj2(proj2(proj2(proj2(proj2 Current)))))Member Slot)as(v & n & Zone & Start & End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q & j & Src & Z)|(l' & Observed & Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as <-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End QvM.

Module QbhW.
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
Import Parameters.
Import alignment.
Import QXE QnP QpL QU QUC QQ Qab QcQ Qac QN QT QJ Qaf Qaa QbT Qaq Qae Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD8 QjG Qx1 QgC Qc4 QbM QG Qe4.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Import QaCj Qbdi QaNk QiI Qxe QdJ QxM QaL QnS Qar Qah.
Import QaEA Qbet.
Import Qbf0 QvM.
End QbhW.
