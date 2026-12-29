From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0041 ProofBatch0039 ProofBatch0024 ProofBatch0034 ProofBatch0040 ProofBatch0042 ProofBatch0009 ProofBatch0017 ProofBatch0015 ProofBatch0008 ProofBatch0027 ProofBatch0019 ProofBatch0030 ProofBatch0020 ProofBatch0033 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QaIB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA.
Lemma Yc5U {F} root(start:state 64 F)a ch out slots:
mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->
w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall call s,reached root start call s ->Yc5N call=true ->YaJ(w2n a+8)(globals s)) ->
forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->
reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(YaD(Yc5O slots)_ _ _ _ eq_refl E)as(u&Merge&End).
destruct(YaD Yc4t _ _ _ _ eq_refl End)as(z&Rel&R).
assert(Here:reached root start(Yc5O slots)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl)as(hp&H&Low&Hi);pose proof(YP _ _(proj1 M)_ _ Here)as C.
pose proof(Yc4j s u(loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out")hp out slots C H Hi O eq_refl Cap Fit Merge)as W.
rewrite(Ypb _ _ _ R);change(memory z a=memory s a);rewrite(Yc4v u z(eq_trans(evaluate_code_invariant _ _ _ _ Merge)C)Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test&Next).
assert(Fall:QcK.falls_through(Yc5M op)=true)by(destruct op;reflexivity).
destruct(YaD(Yc5M op)_ _ _ _ Fall E)as(u&Field&Tail).
assert(Here:reached root start(Yc5M op)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here(field_observed op))as(hp&H&Low&Hi).
pose proof(field_frame s u hp ch a(slots*32)op(path_mapped _ _ _ _ M Here)H Hi Low Ch Room Old Test Field)as W.
assert(L:locals u=locals s)by(destruct op;exact(proj1(YxT _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)At Tail);exact W.
Qed.
Definition Yc5V(p:prog 64):=forall F(s t:state 64 F)hp out ret,mapped s ->Yo s hp ->
w2n hp<=w2n Yz ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yc4T s t hp out.
Theorem Yc5W slots p:slots<=2^58 ->Yc5R slots p ->Yc5V p.
Proof.
intros Cap(Shape&Fields&Marks&Pure&NoInit)F s t hp out ret M H Fit O Room E;set(ops:=Yc5Q p)in*.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(Yc5T s t(strlit "ch")_(emit_fields slots ops)hp out(slots*32)ret ltac:(discriminate)M H Fit O
ltac:(change(2^58)with 288230376151711744 in Cap;change(dimword 64)with 18446744073709551616;lia)Size E)as(b&fin&Site&Ch&Ob&CellsFit&Mem&Tail&End).
change(reached(Yc5P slots ops)s(emit_fields slots ops)b)in Site;rewrite<-Shape in Site.
intros a Old Outside;assert(Floor:YaJ(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->Yc5N call=true ->YaJ(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(Ym9 p s _(proj1 M)_ Yc5N field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)p s q y(proj1 M)NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
rewrite End,(Yc5U p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
Qed.
End QaIB.

Module QaIC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB.
Theorem Yc5X:Yc5V(Yh guestFn_htr_withdrawal).
Proof. apply(Yc5W 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc5Y:Yc5V(Yh guestFn_htr_deposit).
Proof. apply(Yc5W 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc5Z:Yc5V(Yh guestFn_htr_wdreq).
Proof. apply(Yc5W 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc5a:Yc5V(Yh guestFn_htr_cons).
Proof. apply(Yc5W 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc5b:Yc5V(Yh guestFn_htr_bdep).
Proof. apply(Yc5W 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc5c:Yc5V(Yh guestFn_htr_bexit).
Proof. apply(Yc5W 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
End QaIC.

Module QaID.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC.
Lemma Yc5d {F}(s t:state 64 F)f key body src dst hp out:
FLOOKUP Yi(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->
Yc5V body ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->Yc4T s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc5e {F}(s t:state 64 F)f src dst hp out:
List.In f["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->Yc4T s t hp out.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(Yc5d s t _(strlit "w") (Yh guestFn_htr_withdrawal)src dst hp out);[vm_compute;reflexivity|exact Yc5X].
- apply(Yc5d s t _(strlit "e") (Yh guestFn_htr_deposit)src dst hp out);[vm_compute;reflexivity|exact Yc5Y].
- apply(Yc5d s t _(strlit "e") (Yh guestFn_htr_wdreq)src dst hp out);[vm_compute;reflexivity|exact Yc5Z].
- apply(Yc5d s t _(strlit "e") (Yh guestFn_htr_cons)src dst hp out);[vm_compute;reflexivity|exact Yc5a].
- apply(Yc5d s t _(strlit "e") (Yh guestFn_htr_bdep)src dst hp out);[vm_compute;reflexivity|exact Yc5b].
- apply(Yc5d s t _(strlit "e") (Yh guestFn_htr_bexit)src dst hp out);[vm_compute;reflexivity|exact Yc5c].
Qed.
End QaID.

Module QaIE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm.
Definition Yc5f:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition Yc5g:=indexed_address(strlit "roots")(strlit "i")32.
Definition Yc5h(c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c))))
(discard(snd c)[Yc5f;Yc5g])panLang.Skip.
Definition Yc5i:list(N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition Yc5j:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with[]=>Yc5j|c::rest=>Seq(Yc5h c)(request_dispatch rest)end.
Definition Yc5k:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While Yc5k(request_dispatch Yc5i).


Definition Yc5l(p:prog 64):=existsb(fun c=>bool_decide(p=Yc5h c))Yc5i.
Lemma Yc5m c:In c Yc5i ->Yc5l(Yc5h c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma Yc5n {F}(s t:state 64 F)c roots i n hp a:
In c Yc5i ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->
w2n a+8<=w2n roots ->evaluate(Yc5h c,s)=(None,t) ->locals t=locals s/\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(Yb4b _ _ _ _ _ E)as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(Ygp roots i 32)=w2n roots+32*w2n i).
{ unfold Ygp,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(YxT _ _ _ _ Call))|].
apply(Yc5e s t(snd c)Yc5f Yc5g hp(Ygp roots i 32)Name M H Hi
(Yus _ _ _ _ _ _ R I)ltac:(rewrite Addr;lia)Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;auto.
Qed.
Lemma Yc5o {F} root(start:state 64 F)a roots i n:
mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p s,reached root start p s ->Yc5l p=true ->YaJ(w2n a+8)(globals s)) ->
forall cs,incl cs Yc5i ->forall s t,reached root start(request_dispatch cs)s ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->
exists u,reached root start Yc5j u/\locals u=locals s/\memory u a=memory s a/\evaluate(Yc5j,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(Ya4 _ _ _ _ E)as(u&Choice&Tail).
assert(At:reached root start(Yc5h c)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c Yc5i)by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(Yc5m _ Member))as(hp&H&Old&Hi).
destruct(Yc5n s u c roots i n hp a Member(path_mapped _ _ _ _ M At)H Hi Old R I Less Room Below Choice)as(L&W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X)u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])
ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact I)Tail)as(v&Last&Ls&Cell&Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
Qed.
End QaIE.

Module QaIF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY.
Lemma Yc5p {F}(s:state 64 F)j n w:j<=n ->n<=2^32 ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->eval s Yc5k=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[Yc5k loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Ye5 in*;
change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small in*by lia;lia.
Qed.
Theorem Yc5q {F} root(start s t:state 64 F)roots n a:
mapped start ->reached root start request_hash_loop s ->n<=2^32 ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p st,reached root start p st ->Yc5l p=true ->YaJ(w2n a+8)(globals st)) ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->
Ya st(strlit "roots")roots ->Ya st(strlit "i")(n2w j) ->Ya st(strlit "n")(n2w n) ->
evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j<- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st Yc5k)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as<-;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch Yc5i)in*;destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ body eq_refl _ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(Yc5p st j n w Le Bound Is Ns G Nz)as Less.
assert(Here:reached root start body(dec_clock st))by(eapply reached_child;[exact At|apply(while_body_run Yc5k body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]).
destruct(Yc5o root start a roots(n2w j)n Map ltac:(rewrite Bits;exact Less)Room Old Floor Yc5i
(fun _ P=>P) (dec_clock st)z Here Rs Is Step)as(u&_&_&Cell&Bump).
destruct(YcX _ _ _ _ Bump)as(x&V&Z);assert(W:memory z a=memory st a)by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z)by(eapply reached_child;[exact At|apply(while_next_run Yc5k body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(YhS(strlit "roots")body 0 eq_refl(dec_clock st)roots Rs)as R2;
pose proof(YhS(strlit "n")body 0 eq_refl(dec_clock st) (n2w n)Ns)as N2;
pose proof(YhS(strlit "i")body 1 eq_refl(dec_clock st) (n2w j)Is)as I2;
rewrite Step,(proj1 WORD_ADD_0)in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z)ltac:(lia)z(j+1)eq_refl ltac:(lia)Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia)Site R I Nw Run).
Qed.
End QaIF.

Module QaIG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIF.
Definition Yc5r(p:prog 64):=match p with
|If _(panLang.Call _ f _)_=>existsb(fun c=>bool_decide(f=strlit(snd c)))Yc5i
|_=>false end.
Lemma Yc5s p:Yc5l p=true ->Yc5r p=true.
Proof. intros Check;apply existsb_exists in Check as(c&Member&Eq);apply bool_decide_spec in Eq;subst p;
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(YaG Yc5r QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc5t {F}(s t:state 64 F)roots n a:
mapped s ->YaJ(w2n a+8)(globals s) ->n<=2^32 ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(Yc5q request_hash_loop s s t roots n a M(reached_root _ _)Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(Ym9 request_hash_loop s _(proj1 M)_ Yc5r request_choice_writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Floor p st Path(Yc5s p Mark)).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)request_hash_loop s q y(proj1 M)
ltac:(vm_compute;reflexivity)Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaIG.

Module QaIH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIA.
Definition Yc5u:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma Yc5v {F}(s:state 64 F)n:
Ya s(strlit "n")(n2w n) ->eval s Yc5u=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yc5u eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma Yc5w {F}(s t:state 64 F)tail hp out n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
evaluate(Yc5S(strlit "roots")Yc5u tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached(Yc5S(strlit "roots")Yc5u tail)s tail b/\
Ya b(strlit "roots")hp/\Ya b(strlit "out")out/\Ya b(strlit "n")(n2w n) /\
w2n hp+(n*32+32)<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=Yc5S(strlit "roots")Yc5u tail).
assert(Small:n*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
destruct(YrX _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qtw.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydk _(YbQ 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yi)by(exact(YP p s(proj1 M)_ _ At)).
destruct(YrX _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn[extra.OPT_MMAP]in A;rewrite(Yc5v c n Nc)in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en y(n2w(n*32+32))r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yab hp(n2w(n*32+32))))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaIH.

Module QaII.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHw QaHx QaHy Qa06 QaI4 QaHs QaHl QaHg.
Lemma Yc5x {F}(s t:state 64 F)data count dest hp out n:mapped s ->
Yo s hp ->w2n hp<=w2n Yz ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->Yc4T s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc58 en z hp out n rv M H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc5y:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition Yc5z:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition Yc60 {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,
w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem Yc61 {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(YaD Yc5y _ _ _ _ eq_refl E)as(u&Build&Tail).
destruct(YaD Yc5z _ _ _ _ eq_refl Tail)as(v&Mix&R).
pose proof(Yc5x s u(loc "roots")(loc "n")(loc "out")hp out n M H Fit O Nw Bound Room Build)as W.
pose proof(proj1(YxT _ _ _ _ Build))as Lu.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_&Entries&_);rewrite(Yap _ _ Entries(Yc5y,s)(proj1 M)eq_refl _ _ Build);exact Sc. }
destruct(YbC _ _ _ _ _ Mix Logic.I)as(args&pc&ls&sh&rv&last&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval u(loc "out")=Some(ValWord out))in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M))as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(Yc3e en last scratch out rv Cu Su ltac:(unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ScratchFit Room Run)as Wm end.
intros a Old S D;rewrite(Ypb _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End QaII.

Module QaIJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHw QaHx QaHy Qa06 QaI4 QaHs QaHl QaHg QaII QaI6 QaI5 QaI1 QaI7.
Lemma Yc62 {F}(s t:state 64 F)data count len dest hp scratch out n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc61 en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc63:=discard "htr_plist_chunks"[Yc5C 0;Yc5C 1;loc "n";loc "out"].
Theorem Yc64 {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Yc5D s t(Seq Yc63 release_return)hp out n ret M H Fit Nw O Cap E)
as(b&fin&next&Mb&Range&Hn&Count&Ob&_&Sb&Tmp&Body&End).
destruct(YaD Yc63 _ _ _ _ eq_refl Body)as(u&ListRun&Rest).
destruct(YaD Yc4t _ _ _ _ eq_refl Rest)as(z&Rel&R).
pose proof(Yc62 b u(Yc5C 0)(Yc5C 1)(loc "n")(loc "out")next scratch out((n+31)/32)Mb Hn(proj2 Range)
(eq_trans Sb Sc)Ob Count ltac:(change(2^32)with 4294967296 in Cap|-*;lia)Safe Room ListRun)as W.
intros a Old S D;rewrite End,(Ypb _ _ _ R);change(memory z a=memory s a);rewrite(Yc4v u z(eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb))Rel).
rewrite(W a ltac:(lia)S D);apply Tmp;left;exact Old.
Qed.
End QaIJ.

Module QaIK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII.
Definition Yc65:=Yh guestFn_htr_request_list.
Definition Yc66:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition Yc67:=Seq request_hash_loop(Seq Yc66 release_return).
Definition Yc68(p:prog 64):=match p with While _(Seq h _)=>Yc5r h
|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(YaG Yc68 QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc69 {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yc65,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Yc5w s t(Dec(strlit "i")One(panLang.Const(n2w 0))Yc67)hp out n ret M H Fit O Nw Cap E)
as(b&fin&Site&Roots&Ob&Nb&Space&Before&Decl&End).
change(reached Yc65 s(Dec(strlit "i")One(panLang.Const(n2w 0))Yc67)b)in Site.
destruct(Yc02 _ _ _ _ Yc65 s b fin ret Site Decl)as(v&f&Zero&Inside&Body&End2).
injection Zero as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st)in*end.
destruct(Qay.Ydq request_hash_loop _ _ _ _(fun x z v X=>YfQ request_hash_loop eq_refl x z _ X)Body)as(u&Loop&Tail).
destruct(YaD Yc66 _ _ _ _ eq_refl Tail)as(y&Hash&Close).
destruct(YaD Yc4t _ _ _ _ eq_refl Close)as(z&Release&Done).
assert(At:reached Yc65 s request_hash_loop c)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached Yc65 s Yc66 u)by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:Ya c(strlit "roots")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:Ya c(strlit "out")out)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(YhS(strlit "out")request_hash_loop 0 eq_refl c out Oc)as Ou;
pose proof(YhS(strlit "n")request_hash_loop 0 eq_refl c(n2w n)Nc)as Nu;rewrite Loop,(proj1 WORD_ADD_0)in Ou,Nu.
destruct length_path_checks as(_&K&_);pose proof(proj2(Yak _ _ K Yc65 s _ _(proj1 M)eq_refl Final))as Key.
intros a Old Sep D;assert(Floor:YaJ(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached Yc65 s p st ->Yc68 p=true ->YaJ(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(Ym9 Yc65 s _(proj1 M)_ Yc68 request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yc65 s q y0(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
pose proof(Yc5t c u hp n a(path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl)Cap Rc(YaS _ _ _)Nc ltac:(lia)Old Loop)as W.
destruct(Floors _ _ Final eq_refl)as(next&Hn&Low&Hi).
pose proof(Yc62 u y(loc "roots")(loc "n")(loc "n")(loc "out")next scratch out n(path_mapped _ _ _ _ M Final)Hn Hi(eq_trans Key Sc)Ou Nu Cap Safe Room Hash a Low Sep D)as V.
rewrite End,End2,(Ypb _ _ _ Done);change(memory z a=memory s a);
rewrite(Yc4v y z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YP _ _(proj1 M)_ _ Final))Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End QaIK.

Module QaIL.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.

Import Qa6l.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=
exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->
let v:=Yb4j a j r in
if v<? d then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb4k a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb4j;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb4j in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QaIL.

Module QaIM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD.
Local Opaque evaluate.
Import QaIL.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\
w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j:
j<64 ->division_state s a(N.succ j) ->evaluate(Yb4p,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya4 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcX _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya4 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcX _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4n=Some rv)in V.
rewrite(Yb4s u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4j(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4j;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4o,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4o evaluate_body eval QB0.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya4 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcX _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QB0.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcX _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4I=Some val)in V.
rewrite(Yb4t y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4M;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QaIM.

Module QaIN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD Qa6n Qhu QaZ.
Local Opaque evaluate.
Import Qa6o QaIL QaIM.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(Yb4q,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4q evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2N eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4p,dec_clock s))as[res u]eqn:Body.
destruct(Yb4Q Yb4p eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yb4v,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4q Yb4u,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4q,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YL3(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4q eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4u evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4w,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4w Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4x s)in E.
change Yb4x with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QaIN.

Module QaIO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8.
Definition Yc6A(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition Yc6B(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yc6C {F}(s t:state 64 F)g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(Yb4b _ _ _ _ _ E)as[Call|Skip];[exact(proj1(YxT _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity]. Qed.
Theorem Yc6D {F}(s t:state 64 F)bytes stride ret:
code s=Yi ->Ya s(strlit "len")bytes ->Ya s(strlit "sz")(n2w stride) ->0<stride<=192 ->
evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size,Len in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body)as ->end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD(Yc6A YbyD)_ _ _ _ eq_refl Tail)as(u&G1&Suffix).
destruct(YaD(Yc6A(Yc6B YbyD))_ _ _ _ eq_refl Suffix)as(y&G2&End).
assert(L:locals y=locals b)by(exact(eq_trans(Yc6C u y _ _ G2)(Yc6C b u _ _ G1))).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End.
unfold b in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt(structs y)One<=?32 then(Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y)else(Some Error,y))=(Some(panSem.Return ret),last))in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate].
Qed.
End QaIO.

Module QaIP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Definition Yc6E:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma Yc6F {F}(s t:state 64 F)offs j:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "i")(n2w(j+1)) ->j<1073741824 ->
evaluate(Y5E,s)=(None,t) ->exists prev cur,
memory s(Ygp offs(n2w j)8)=panSem.Word prev/\memory s(Ygp offs(n2w(j+1))8)=panSem.Word cur/\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If YbyW(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)YbyY),s)=(None,t))in E.
destruct(YdU _ _ _ _ _ _ E)as(v&last&Read&Run&_);destruct(Yg0 _ _ _ Read)as(cur& ->).
destruct(Ya4 _ _ _ _ Run)as(u&Gate&Rest);set(en:=set_var(strlit "o")(ValWord cur)s)in*.
pose proof(YbyS en u YbyW(n2w 10)C Gate)as Pass.
rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u))in Gate;
rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;injection Gate as<-.
destruct(Ya4 _ _ _ _ Rest)as(y&Guard&Bump).
assert(Id:Ya en(strlit "i")(n2w(j+1)))by(apply Yat;[discriminate|exact I]).
assert(Base:Ya en(strlit "offs")offs)by(apply Yat;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn[loc eval];rewrite Id;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One Yc6E))
(discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y))in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Positive in Guard.
pose proof(YbyS en y _(n2w 11)C Guard)as Good.
assert(Cur:Ya en(strlit "o")cur)by apply YaS.
change(match eval en(loc "o"),eval en(panLang.Load One Yc6E)with
|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if(x<+z)%w then(n2w 1:word 64)else n2w 0))|_,_=>None end=Some(ValWord(n2w 0)))in Good.
change(eval en(loc "o")=Some(ValWord cur))in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One Yc6E))as[[[prev]| | ]|]eqn:P;try discriminate Good.
cbn[ValWord]in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en Yc6E=Some(ValWord(Ygp offs(n2w j)8))).
{ unfold Yc6E;cbn[eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(Yus _ _ _ _ _ _ Base Id);change(Some(ValWord(Ygp offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(Ygp offs(n2w j)8)));unfold Ygp;rewrite<-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(Ymk en _ _ _ Addr P)|split;[exact(Ymk s _ _ _(Yus _ _ _ _ _ _ O I)Read)|lia]].
Qed.
End QaIP.

Module QaIQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay.
Definition Yc6G {F}(s:state 64 F)offs k:=exists prev cur,
memory s(Ygp offs(n2w k)8)=panSem.Word prev/\memory s(Ygp offs(n2w(k+1))8)=panSem.Word cur/\w2n prev<=w2n cur.
Theorem Yc6H {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(YbyU,s)=(None,t) ->Yc6G s offs k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t C O Fix L N I Bounds Small Run.
unfold YbyU in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybya s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y5E,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YuI Y5E eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j(k+1))as[->|Later];[exact(Yc6F(dec_clock s)u offs k C O I ltac:(lia)Row)|].
assert(Stay:forall key,QaP.framed key Y5E=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaP.Ybk _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhS(strlit "i")Y5E 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaP.framed key Y5E=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(prev&cur&Prev&Cur&Order).
pose proof(Ydk _(YbQ 3)Y5E eq_refl(dec_clock s)u _ C Row)as D;exists prev,cur;rewrite<-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem Yc6I {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Yc6G s offs k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq Ya2a(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbyU Ya2b)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2a,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMi F(fun _=>False)YbyU)by(apply YaMj;intros a b w R;exact(YuI Y5E eq_refl _ _ _ R)).
destruct(Ydq _ _ _ _ _ No Run)as(u&Loop&Tail).
injection Init as<-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yat;congruence).
exact(Yc6H offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaS)ltac:(lia)Small Loop).
Qed.
End QaIQ.

Module QaIR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV QaIO Qk7 QaG QaGf.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off(keys:list(string*string)):prog 64:=match keys with
|[]=>panLang.Return(loc "rq")
|(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(Y4t "p" o))
(Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs))end.
Definition Yc6J:=match find_binding(strlit "n4")(Yh guestFn_decode_requests)with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:Yc6J=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout(mem:word 64->word_lab 64)rq base off(keys:list(string*string)) (v:string->word 64):Prop:=
match keys with[]=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w/\
mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base(off+16)xs v end.
Lemma Yc6K {F} keys:forall off(s t:state 64 F)rq base v ret,
Ya s(strlit "rq")rq ->Ya s(strlit "p")base ->
(forall o n,In(o,n)keys ->Ya s(strlit o)(v o) /\Ya s(strlit n)(v n)) ->
w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->
evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->
ret=ValWord rq/\request_rows_layout(memory t)rq base off keys v/\
forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n]rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn[emit_request_rows loc evaluate_body eval]in Run;rewrite R in Run;destruct(_<=?_)in Run;[injection Run as<- <-;repeat split;auto|discriminate].
- destruct(YcO _ _ _ _ _ _ Run)as(u&Ptr&Tail);destruct(YcO _ _ _ _ _ _ Tail)as(z&Count&Rest).
destruct(Values o n(or_introl eq_refl))as(O&Nw).
pose proof(proj1(Ybj _ _ _ _ Ptr))as L1;pose proof(proj1(Ybj _ _ _ _ Count))as L2.
assert(Ru:Ya u(strlit "rq")rq)by(unfold Ya;rewrite L1;exact R).
assert(Nu:Ya u(strlit n)(v n))by(unfold Ya;rewrite L1;exact Nw).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ R) (Y2h s "p" o base(v o)P O)Ptr)as(_&A&Other1).
destruct(YbH u z _(loc n)_(v n) (Ybd _ _ _ _ Ru)Nu Count)as(_&B&Other2).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16)z t rq base v ret ltac:(unfold Ya;rewrite L2,L1;exact R)ltac:(unfold Ya;rewrite L2,L1;exact P)
ltac:(intros x y InTail;unfold Ya;rewrite L2,L1;apply Values;right;exact InTail)ltac:(lia)Rest)as(Ret&Layout&Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yq;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8))by(apply Yq;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;lia).
split;[exact Ret|];split.
+cbn[request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n)in Eq;lia);reflexivity.
Qed.
End QaIR.

Module QaIS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition Yc6L:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;
Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition Yc6M op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition Yc6N op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count")
[Yc6M op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with[]=>tail|op::xs=>Yc6N op(bind_counts xs tail)end.
Definition Yc6O:=match find_binding(strlit "n0")(Yh guestFn_decode_requests)with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:Yc6O=bind_counts Yc6L Yc6J.
Proof. reflexivity. Qed.
Definition Yc6P {F}(s:state 64 F)ready(v:string->word 64):=forall key,In key ready ->Ya s(strlit key)(v key).
Definition count_value(v:string->word 64)op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready(v:string->word 64)ops:Prop:=match ops with[]=>True|op::xs=>
In(lower_key op)ready/\In(upper_key op)ready/\0<record_width op<=192/\v(count_key op)=count_value v op/\
count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with[]=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem Yc6Q {F} ops:forall ready v tail(s t:state 64 F)ret,
code s=Yi ->Yc6P s ready v ->count_checks ready v ops ->
evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=Yi/\Yc6P b(bound_keys ready ops)v/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo&Hi&Width&Ans&Next).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(V:eval s(Yc6M op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn[Yc6M loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yc6D en z _(record_width op)val C eq_refl eq_refl Width Call)as A end.
change(val=ValWord(count_value v op))in A;rewrite<-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(L:Yc6P b(count_key op::ready)v).
{ intros key[<-|K];[apply YaS|];destruct(decide(key=count_key op))as[->|Ne];[apply YaS|].
apply Yat;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)L Next Run).
Qed.
End QaIS.

Module QaIT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS.
Definition Yc6R:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition Yc6S(v:string->word 64)k:=match List.find(fun op=>bool_decide(k=count_key op))Yc6L with
|Some op=>count_value v op|None=>v k end.
Lemma Yc6T v:count_checks Yc6R(Yc6S v)Yc6L.
Proof. cbn[count_checks Yc6L];repeat split;try reflexivity;try(cbn[Yc6R lower_key upper_key count_key List.In];tauto);try(cbn[record_width];lia). Qed.
Lemma Yc6U v k:In k Yc6R ->Yc6S v k=v k.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem Yc6V {F}(s t:state 64 F)v ret:
code s=Yi ->Yc6P s Yc6R v ->w2n(v "rq")+80<dimword 64 ->
evaluate(Yc6O,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(Yc6S v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(Yc6Q Yc6L Yc6R(Yc6S v)Yc6J s t ret C
ltac:(intros key K;rewrite(Yc6U v key K);exact(L key K)) (Yc6T v)E)
as(b&fin&_&Loc&Stores&Mem);rewrite installed_request_rows in Stores.
assert(R:Ya b(strlit "rq")(v "rq"))by(apply(Loc "rq");cbn;tauto).
assert(P:Ya b(strlit "p")(v "p"))by(apply(Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->Ya b(strlit o)(Yc6S v o) /\Ya b(strlit n)(Yc6S v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;split;apply Loc;cbn;tauto. }
destruct(Yc6K request_keys 0 b fin(v "rq") (v "p") (Yc6S v)ret R P Fields
ltac:(change(w2n(v "rq")+0+80<dimword 64);lia)Stores)as(Answer&Table&_);rewrite<-Mem;exact(conj Answer Table).
Qed.
Lemma Yc6W mem rq base off keys v:request_rows_layout mem rq base off keys v ->
forall k o n,List.nth_error keys k=Some(o,n) ->
mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0]tail IH];intros off Table[|k]o n At;try discriminate At.
- injection At as<- <-;replace(off+16*N.of_nat O+8)with(off+8)by(change(N.of_nat O)with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8)with(off+16+16*N.of_nat k+8)by lia;
exact(IH _(proj2(proj2 Table))_ _ _ At).
Qed.
End QaIT.

Module QaIU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT.
Definition Yc6X:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else
Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with[]=>tail|(k,off)::xs=>
Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail)end.
Example installed_offset_bindings:Ybz6=bind_request_offsets Yc6X Yc6O.
Proof. reflexivity. Qed.
Lemma Yc6Y {F}(s:state 64 F)scratch off:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0)as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready(rows:list(string*N)):=match rows with[]=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma Yc6Z {F} rows:forall ready v tail(s t:state 64 F)scratch ret,
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yc6P s ready v ->
(forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->
evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=Yi/\Yc6P b(offset_keys ready rows)v/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off]xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(val&z&Read&Tail& ->).
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Yc6Y s scratch off G)Read)as Cell.
rewrite(Cells k off(or_introl eq_refl))in Cell;injection Cell as<-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:Yc6P b(k::ready)v).
{ intros key[<-|K];[apply YaS|];destruct(decide(key=k))as[->|Ne];[apply YaS|apply Yat;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH(k::ready)v tail b z scratch ret C G Lb(fun name d InTail=>Cells name d(or_intror InTail))Tail).
Qed.
Theorem Yc6a {F}(s t:state 64 F)scratch v ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yc6P s["rq";"p";"len"]v ->
(forall k off,In(k,off)Yc6X ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->
evaluate(Ybz6,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(Yc6S v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(Yc6Z Yc6X["rq";"p";"len"]v Yc6O s t scratch ret C G L Cells E)as(b&fin&Cb&Vars&Body&End).
rewrite<-End;refine(Yc6V b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn[offset_keys Yc6X Yc6R List.In]in*;tauto.
Qed.
End QaIU.

Module QaIV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV QaIO.
Definition Yc6b:list N:=[192;76;116;184;68].
Definition Yc6c {F}(s:state 64 F)offs(len:word 64)k lo hi:=
memory s(Ygp offs(n2w k)8)=panSem.Word lo/\
(if k=?4 then hi=len else memory s(Ygp offs(n2w(k+1))8)=panSem.Word hi).
Theorem Yc6d {F}(s t:state 64 F)offs len ret:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
forall k,k<5 ->exists lo hi,Yc6c s offs len k lo hi/\w2n lo<=w2n hi<=w2n len/\
w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(Ybyd s t offs(n2w 20)len 5 k ret C O X L N K ltac:(lia)E)as(lo&Read&Lo).
destruct(N.eqb_spec k 4)as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(Yc6I s t offs(n2w 20)len 5 k ret C O X L N ltac:(lia)ltac:(lia)E)as(prev&hi&P&H&Ordered).
rewrite Read in P;injection P as<-.
destruct(Ybyd s t offs(n2w 20)len 5(k+1)ret C O X L N ltac:(lia)ltac:(lia)E)as(last&R&Range);rewrite H in R;injection R as<-.
exists lo,hi;split;[unfold Yc6c;rewrite(proj2(N.eqb_neq k 4)NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End QaIV.

Module QaIW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk.
Definition Yc6e(mem:word 64->word_lab 64)(scratch:word 64)k:=match mem(Ygp scratch(n2w k)8)with panSem.Word w=>w end.
Definition Yc6f mem scratch(rq base len:word 64)(key:string):word 64:=
if bool_decide(key="rq")then rq else if bool_decide(key="p")then base else if bool_decide(key="len")then len else
if bool_decide(key="o0")then Yc6e mem scratch 0 else if bool_decide(key="o1")then Yc6e mem scratch 1 else
if bool_decide(key="o2")then Yc6e mem scratch 2 else if bool_decide(key="o3")then Yc6e mem scratch 3 else Yc6e mem scratch 4.
Definition Yc6g(mem:word 64->word_lab 64)scratch(len:word 64):=forall k,k<5 ->
let lo:=Yc6e mem scratch k in let hi:=if k=?4 then len else Yc6e mem scratch(k+1)in
mem(Ygp scratch(n2w k)8)=panSem.Word lo/\w2n lo<=w2n hi<=w2n len.
Lemma Yc6h {F}(s t:state 64 F)scratch len ret:code s=Yi ->
Ya s(strlit "offs")scratch ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Yc6g(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(Yc6d s t scratch len ret C O X L N E k K)as(lo&hi& (Read&Last) &Range&_).
unfold Yc6e;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma Yc6i mem scratch rq base len:Yc6g mem scratch len ->
forall k off,In(k,off)Yc6X ->mem(scratch+n2w off)%w=panSem.Word(Yc6f mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition Yc6j(mem:word 64->word_lab 64)(rq:word 64):=forall k width,
List.nth_error Yc6b k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma Yc6k(lo hi len:word 64)width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->
w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma Yc6l mem scratch rq base len final:Yc6g mem scratch len ->w2n len<=2^32 ->
request_rows_layout final rq base 0 request_keys(Yc6S(Yc6f mem scratch rq base len)) ->Yc6j final rq.
Proof.
intros Valid Cap Table[|[|[|[|[|k]]]]]width W;try(destruct k;discriminate W);injection W as<-.
- pose proof(Yc6W final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl)as Cell.
exists(w2n(Yc6e mem scratch 1-Yc6e mem scratch 0)%w/192);split;[exact Cell|exact(Yc6k _ _ len 192(proj2(Valid 0 ltac:(lia)))Cap)].
- pose proof(Yc6W final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl)as Cell.
exists(w2n(Yc6e mem scratch 2-Yc6e mem scratch 1)%w/76);split;[exact Cell|exact(Yc6k _ _ len 76(proj2(Valid 1 ltac:(lia)))Cap)].
- pose proof(Yc6W final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl)as Cell.
exists(w2n(Yc6e mem scratch 3-Yc6e mem scratch 2)%w/116);split;[exact Cell|exact(Yc6k _ _ len 116(proj2(Valid 2 ltac:(lia)))Cap)].
- pose proof(Yc6W final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl)as Cell.
exists(w2n(Yc6e mem scratch 4-Yc6e mem scratch 3)%w/184);split;[exact Cell|exact(Yc6k _ _ len 184(proj2(Valid 3 ltac:(lia)))Cap)].
- pose proof(Yc6W final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl)as Cell.
exists(w2n(len-Yc6e mem scratch 4)%w/68);split;[exact Cell|exact(Yc6k _ _ len 68(proj2(Valid 4 ltac:(lia)))Cap)].
Qed.
End QaIW.

Module QaIX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg.
Lemma Yc6m {F}(s t:state 64 F)scratch len:code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->
evaluate(YbzP,s)=(None,t) ->Yc6g(memory s)scratch len.
Proof.
intros C G Len E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Len,G in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yc6h en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body)end.
Qed.
Lemma Yc6n {F}(s t:state 64 F)scratch hp base len ret:mapped s ->Yo s hp ->
w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->Yc6g(memory s)scratch len ->
evaluate(YbzQ,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Yc6j(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 80)val(proj1 M)eq_refl Alloc)as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(Yo s ptr)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit);change(w2n hp+80<=w2n(Yab hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
set(v:=Yc6f(memory s)scratch hp base len).
assert(B:memory b=memory s)by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch))by(unfold b;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:Yc6P b["rq";"p";"len"]v).
{ intros k[<-|[<-|[<-|[]]]];unfold b;[apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact Len]]. }
destruct(Yc6a b last scratch v ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))Sb Vars
ltac:(rewrite B;apply Yc6i;exact Valid)ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(Yab hp(n2w 80)));lia)Tail)as(Answer&Layout).
split;[exact Answer|exact(Yc6l(memory s)scratch hp base len(memory last)Valid Cap Layout)].
Qed.
End QaIX.

Module QaIY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK.
Lemma Yc6o {F}(s t:state 64 F)kind src count stride dest hp scratch out n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(Yc65,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc69 en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaIY.

Module QaIZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN Qow Qex.
Import alignment.
Import QaHh QaHi QaHj QaFJ Qa6F Qk7 QaHm.
Definition Yc6p:=Cmp Less(loc "i")(loc "n").
Definition Yc6q:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition Yc6r:=Op Add[loc "act";Yc6q].
Definition Yc6s:=Op Or[LoadByte Yc6r;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte Yc6r Yc6s.
Definition Yc6t:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition Yc6u:=While Yc6p(Seq set_active Yc6t).
Lemma Yc6v {F}(s:state 64 F)base i:Ya s(strlit "act")base ->Ya s(strlit "i")(n2w i) ->
i<dimword 64 ->eval s Yc6r=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s Yc6q=Some(ValWord(n2w(i/8)))).
{ cbn[Yc6q eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn[Yc6r eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Yc6w {F}(s t:state 64 F)base n:Ya s(strlit "act")base ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->n<=256 ->
w2n base+32<=dimword 64 ->evaluate(Yc6u,s)=(None,t) ->YdH s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>Ya x(strlit "act")base/\Ya x(strlit "n")(n2w n) /\
memory x a=memory s a/\exists i,i<=n/\Ya x(strlit "i")(n2w i)).
assert(S:P s)by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(Yc3f P Yc6p(Seq set_active Yc6t)eq_refl _ s t S E).
intros x u w(Ax&Nx&Old&i&Small&Ix)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(Ybrd x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Bn;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Less;rewrite Bi,Bn in Less.
destruct(Ya4 _ _ _ _ Step)as(z&Store&Inc).
destruct(YEE Yc6r Yc6s(dec_clock x)z(base+n2w(i/8))%w(w2n base)32
(Yc6v(dec_clock x)base i Ax Ix ltac:(change(dimword 64)with 18446744073709551616;lia))
ltac:(rewrite Yq by lia;lia)Store)as(L&_&W).
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn[Yc6t evaluate_body]in Inc;rewrite(Ybd z _ _(n2w 1)Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End QaIZ.

Module QaIa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN Qow Qex.
Import alignment.
Import QaHh QaHi QaFJ Qa6F Qk7.

Import QaHq QaHr QaHp.

Import Qx3 Qa06 QaHj QaHm QaI1 QaIZ QaI4 QaII QaI3 QaHs QaI7.
Definition Yc6x:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition Yc6y:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yc6u(Seq Yc6x release_return)).
Definition Yc6z:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32))
(Seq(YFg(loc "act")(panLang.Const(n2w 32)))Yc6y).
Lemma Yc70 {F}(s t:state 64 F)tmp out n ret:code s=Yi ->Ya s(strlit "tmp")tmp ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(Yc6z,s)=(Some(panSem.Return ret),t) ->Yc4T s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Val&Body& ->);rewrite(Ybd s _ _(n2w 32)Tmp)in Val;injection Val as<-.
set(act:=(tmp+n2w 32)%w)in*;assert(Off:w2n act=w2n tmp+32)by(unfold act;apply Yq;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Ab:Ya b(strlit "act")act)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(YFg(loc "act")(panLang.Const(n2w 32)))_ _ _ _ eq_refl Body)as(u&Clear&Next).
destruct(YPd b u(loc "act")(panLang.Const(n2w 32))act 32 C Ab eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(Lu&_&W0).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(i&last& [= <-] &Runs& ->).
destruct(Ydq Yc6u _ _ _ _(fun x z v X=>YfQ Yc6u eq_refl x z _ X)Runs)as(z&Loop&Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Ae:Ya entry(strlit "act")act)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc6w entry z act n Ae Ie Ne Cap ltac:(lia)Loop)as W1.
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(YafQ(strlit "out")Yc6u eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(YaD Yc6x _ _ _ _ eq_refl Rest)as(y&Hash&End).
destruct(YaD Yc4t _ _ _ _ eq_refl End)as(v&Rel&R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C))as Cz.
pose proof(Yc3U z y(loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash)as W2.
intros a Old D;assert(S:w2n a+8<=w2n act)by lia.
change(memory last a=memory s a);rewrite(Ypb _ _ _ R);change(memory v a=memory s a).
rewrite(Yc4v y v(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)Rel),(W2 a D),(W1 a(or_introl S));exact(W0 a(or_introl S)).
Qed.
Definition Yc71:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition Yc72:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq Yc71 Yc6z).
Theorem Yc73 {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->Yc4T s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc52 s t Yc72 hp ret M H E)as(b&fin&Mb&Lb&Db&B&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yc51 b fin(strlit "tmp")(panLang.Const(n2w 64))_ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)
as(c&last&Mc&Lc&Mem&Hc&TempRoom&Limit&Body&End2).
assert(Tc:Ya c(strlit "tmp")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(YaD Yc71 _ _ _ _ eq_refl Body)as(u&Chunks&Tail).
pose proof(w2n_lt(Yab hp(n2w 64)))as Size.
pose proof(Yc5x c u(loc "ch")(loc "n")(loc "tmp")_ hp n Mc Hc Limit Tc Nc ltac:(change(2^32)with 4294967296;lia)ltac:(lia)Chunks)as W.
pose proof(proj1(YxT _ _ _ _ Chunks))as L.
assert(Tu:Ya u(strlit "tmp")hp)by(unfold Ya;rewrite L;exact Tc).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact Oc).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nc).
pose proof(Yc70 u last hp out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc))Tu Ou Nu Cap ltac:(lia)Room Tail)as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaIa.

Module QaIb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa.
Definition Yc74 off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition Yc75 k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition Yc76 k width:=discard "htr_request_list"[panLang.Const(n2w k);Yc74(16*k);
Yc74(16*k+8);panLang.Const(n2w width);Yc75 k].
Fixpoint request_hash_rows k widths tail:=match widths with[]=>tail|w::ws=>Seq(Yc76 k w)(request_hash_rows(k+1)ws tail)end.
Definition Yc77:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition Yc78:=Yh guestFn_htr_requests.
Example request_hash_shape:Yc78=Yc5S(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)])
(request_hash_rows 0 Yc6b(Seq Yc77 release_return)).
Proof. reflexivity. Qed.
Lemma Yc79 k w:List.nth_error Yc6b k=Some w ->N.of_nat k<5/\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate S);injection S as<-;vm_compute;auto. Qed.
Lemma Yc7A {F}(s:state 64 F)k ch:Ya s(strlit "ch")ch ->
eval s(Yc75 k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold Yc75;destruct(N.eqb_spec k 0)as[->|NZ];[change(32*0)with 0;rewrite(proj1 WORD_ADD_0);exact H|apply Ybd;exact H]. Qed.
Lemma Yc7B {F}(s t:state 64 F)k width hp rq ch scratch:
List.nth_error Yc6b k=Some width ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
Ya s(strlit "ch")ch ->Ya s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->
w2n ch+160<=dimword 64 ->Yc6j(memory s)rq ->
evaluate(Yc76(N.of_nat k)width,s)=(None,t) ->
Yc6j(memory t)rq/\Yc60 s t hp scratch(ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(Yc79 k width Width)as(K&Pos);destruct(Table k width Width)as(n&Cell&Bound).
set(j:=N.of_nat k)in*;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&_).
cbn[extra.OPT_MMAP]in Args;change(Yc74(16*j+8))with(panLang.Load One addr)in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(Yc74(16*j))), (eval s(panLang.Load One addr))as[val|]eqn:Read;try discriminate Args.
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w(16*j+8))R)Read)as Actual.
rewrite Cell in Actual;injection Actual as<-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j)by(apply Yq;lia).
assert(Cap:n<=2^32)by(pose proof(N.div_le_upper_bound(2^32)width(2^32)ltac:(lia)ltac:(nia));lia).
pose proof(Yc6o s t _ _ _ _ _ hp scratch(ch+n2w(32*j))%w n M H Hi Sc(Yc7A s j ch Ch)Read Cap
ltac:(pose proof(w2n_lt rq);lia)ltac:(lia)Run)as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel)as(m&V&Small);destruct(Yc79 idx stride Sel)as(Ix&_).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8))by(apply Yq;lia).
exists m;rewrite(Frame(rq+n2w(16*N.of_nat idx+8))%w ltac:(lia)ltac:(right;lia)ltac:(left;lia));auto.
Qed.
End QaIb.

Module QaIc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb.
Definition Yc7C p:=invokes_name(strlit "htr_request_list")p||invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(YaG Yc7C QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc7D {F}(s t:state 64 F)hp out:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yc77,s)=(None,t) ->Yc4T s t hp out.
Proof.
intros M H Fit O Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc73 en z hp out 5 rv M H Fit _ _ ltac:(lia)Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc7E {F} root(start:state 64 F)rq ch out scratch a:
mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->
w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall p st,reached root start p st ->Yc7C p=true ->
YaJ(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->
forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error Yc6b(k+i)%nat=Some width) ->
forall s t ret,Ya s(strlit "rq")rq ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->Yc6j(memory s)rq ->
reached root start(request_hash_rows(N.of_nat k)ws(Seq Yc77 release_return))s ->
evaluate(request_hash_rows(N.of_nat k)ws(Seq Yc77 release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(YaD Yc77 _ _ _ _ eq_refl E)as(u&Hash&End);
destruct(YaD Yc4t _ _ _ _ eq_refl End)as(z&Release&Done).
assert(Here:reached root start Yc77 s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp&H&Low&Hi) &Sc).
pose proof(Yc7D s u hp out(path_mapped _ _ _ _ M Here)H Hi O Room Hash a ltac:(lia)Outside)as W.
rewrite(Ypb _ _ _ Done);change(memory z a=memory s a);rewrite(Yc4v u z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YP _ _(proj1 M)_ _ Here))Release);exact W.
- set(row:=Yc76(N.of_nat k)width).
destruct(YaD row _ _ _ _ eq_refl E)as(u&Call&Tail).
assert(Here:reached root start row s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp&H&Low&Hi) &Sc).
assert(Wid:List.nth_error Yc6b k=Some width)by(pose proof(Sel 0%nat width eq_refl)as W;rewrite Nat.add_0_r in W;exact W).
destruct(Yc7B s u k width hp rq ch scratch Wid(path_mapped _ _ _ _ M Here)H Hi Sc Scratch Ch R Layout ltac:(lia)Fit Table Call)as(Tu&Frame).
pose proof(proj1(YxT _ _ _ _ Call))as L.
replace(N.of_nat k+1)with(N.of_nat(S k))in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq Yc77 release_return))u).
{ replace(N.of_nat(S k))with(N.of_nat k+1)by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH(S k)ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W)u t ret
ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)Tu Next Tail).
apply(Frame a ltac:(lia)Sep);left;rewrite Yq;destruct(Yc79 k width Wid);lia.
Qed.
End QaIc.

Module QaId.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN Qow Qex.
Import alignment.
Import QaHh QaHi QaHj QaFJ Qa6F Qk7 QaHm QaHq QaHr QaHp QaHs QaIA.
Lemma Yc7F {F}(s t:state 64 F)key size tail hp bytes ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(Yc5S key size tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached(Yc5S key size tail)s tail b/\Ya b key hp/\(forall x w,key<>x ->strlit "mark"<>x ->Ya s x w ->Ya b x w) /\
w2n hp+bytes<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=Yc5S key size tail).
destruct(YrX _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qtw.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydk _(YbQ 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yi)by(exact(YP p s(proj1 M)_ _ At)).
destruct(YrX _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en y(n2w bytes)r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yab hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- intros x w Ne1 Ne2 X;unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaId.

Module QaIe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId.
Theorem Yc7G {F}(s t:state 64 F)hp rq out scratch ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "rq")rq ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->Yc6j(memory s)rq ->
evaluate(Yc78,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(Yc7F s t(strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 Yc6b(Seq Yc77 release_return))hp 160 ret M H Hi ltac:(vm_compute;reflexivity)
ltac:(intro;reflexivity)E)as(b&fin&At&Ch&Vars&Fit&Mem&Tail&End).
rewrite<-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:YaJ(N.max(w2n a+8)(w2n rq+80))(globals s))by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached Yc78 s p st ->Yc7C p=true ->
YaJ(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(Ym9 Yc78 s _(proj1 M)_ Yc7C request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yc78 s q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Keys&_);rewrite(proj2(Yak _ _ Keys Yc78 s p st(proj1 M)eq_refl Path));exact Sc. }
rewrite End,(Yc7E Yc78 s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs Yc6b 0%nat
ltac:(intros;assumption)b fin ret(Vars(strlit "rq")rq ltac:(discriminate)ltac:(discriminate)R)Ch(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate)O)
ltac:(rewrite Mem;exact Table)At Tail),Mem;reflexivity.
Qed.
End QaIe.

Module QaIf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe.
Lemma Yc7H {F}(s t:state 64 F)src dest hp rq out scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->Yc6j(memory s)rq ->
evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->Yc60 s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite R,O in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(Yc78,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc7G en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc7I(m m':word 64->word_lab 64)rq:
Yc6j m rq ->(forall off,In off[8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->
Yc6j m' rq.
Proof.
intros T Cells k width W;destruct(T k width W)as(n&V&Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma Yc7J {F}(s t:state 64 F)hp scratch out rq:
Yc6j(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->
(w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->Yc60 s t hp scratch out ->Yc6j(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(Yc7I _ _ _ Table);intros off Row.
assert(Span:off+8<=80)by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yq;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End QaIf.

Module QaIg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ.
Definition Yc7K off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition Yc7L off:=increment(strlit "ch")(n2w off).
Definition Yc7M:=discard "htr_plist_chunks"[Yc7K 8;Yc7K 16;Yc7K 16;Yc7L 32].
Definition Yc7N:=discard "memcpy"[Yc7L 64;Yc7K 24;panLang.Const(n2w 32)].
Definition Yc7O:=discard "htr_requests"[Yc7K 32;Yc7L 96].
Definition Yc7P:=Seq Yc7M(Seq Yc7N(Seq Yc7O Yc4u)).
Definition Yc7Q:=discard "htr_payload"[Yc7K 0;loc "ch"].
Definition Y9s:=Yh guestFn_htr_new_payload_request.
Example full_request_hash_shape:Y9s=Yc5S(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])
(Seq Yc7Q Yc7P).
Proof. reflexivity. Qed.
Lemma Yc7R {F}(s:state 64 F)si off v w:
Ya s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(Yc7K off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(Yg0 _ _ _ Read)as(x& ->);
pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w off)Si)Read)as Cell;rewrite Mem in Cell;injection Cell as<-;reflexivity.
Qed.
Lemma Yc7S {F}(s t:state 64 F)si ch hp scratch n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(Yc7M,s)=(None,t) ->
Yc60 s t hp scratch(ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&A&_).
cbn[extra.OPT_MMAP]in A;destruct(eval s(Yc7K 8)),(eval s(Yc7K 16))as[val|]eqn:Read;try discriminate A.
rewrite(Yc7R s si 16 val _ Si Mem Read)in Read.
exact(Yc62 s t _ _ _ _ hp scratch _ n M H Hi Sc(Ybd _ _ _(n2w 32)Ch)Read Cap Safe ltac:(rewrite Yq;lia)Run).
Qed.
Lemma Yc7T {F}(s t:state 64 F)si ch hp rq scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->
w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->Yc6j(memory s)rq ->
evaluate(Yc7O,s)=(None,t) ->Yc60 s t hp scratch(ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&A&_).
cbn[extra.OPT_MMAP]in A;destruct(eval s(Yc7K 32))as[val|]eqn:Read;[|discriminate A].
rewrite(Yc7R s si 32 val _ Si Mem Read)in Read.
exact(Yc7H s t _ _ hp rq _ scratch M H Hi Read(Ybd _ _ _(n2w 96)Ch)Sc Safe Layout ltac:(rewrite Yq;lia)Table Run).
Qed.
End QaIg.

Module QaIh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9.
Definition payload_hash_body:=Yh guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc5M op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\
forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc7U {F} root(start:state 64 F)ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->Yc5N p=true ->YaJ(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F)ret,Ya s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);
destruct(YaD(Yc5M op)_ _ _ _ ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc5M op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YxT _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold Ya;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem Yc7V {F}(start s t:state 64 F)ch ret:
mapped start ->YaJ(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->evaluate(payload_chunks_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_extra_stage u/\evaluate(payload_extra_stage,u)=(Some(panSem.Return ret),t) /\
locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(Yc7U payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s t ret Ch At E).
intros p st Path Mark;refine(Ym9 payload_hash_body start _(proj1 M)_ Yc5N field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaIh.

Module QaIi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHw QaHx QaHy Qa06 QaI4 QaHs QaHl QaHg QaI7 QaI6 QaI5 QaI1 QaII.
Definition Yc7W:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma Yc7X {F}(s t:state 64 F)src len dst scratch out:code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->
w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a,
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc3e en z scratch out rv C Sc _ Fit Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc7Y:=Seq Yc4t(Seq Yc7W(panLang.Return(panLang.Const(n2w 0)))).
Theorem Yc7Z {F}(s t:state 64 F)hp out scratch n ret:mapped s ->Yo s hp ->
w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(Yc5F s t(loc "limit_chunks")Yc7Y hp out n ret M H Fit O Nw Cap Room E)
as(u&fin&Mu&Ou&Nu&Su&W&Tail&End).
destruct(YaD Yc4t _ _ _ _ eq_refl Tail)as(z&Rel&R2).
destruct(YaD Yc7W _ _ _ _ eq_refl R2)as(v&Mix&R).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_&Entries&_);exact(eq_trans(Yap _ _ Entries(Yc4t,u)(proj1 Mu)eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(Yc7X z v(loc "out")(loc "n")(loc "out")scratch out(eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu))Sz Oz Safe Room Mix)as MixFrame.
intros a Old S D;rewrite End,(Ypb _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(Yc4v u z(proj1 Mu)Rel);exact(W a Old D).
Qed.
End QaIi.

Module QaIj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi.
Definition Yc7a off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition Yc7b:=discard "htr_bytes_list"[Yc7a 16;Yc7a 24;panLang.Const(n2w 1);Yc7L 320].
Definition Yc7c:=skip_fields 3 payload_extra_stage.
Definition Yc7d:=quote_fields(skip_fields 1 payload_extra_stage).
Example payload_extra_checked:payload_extra_stage=Seq Yc7b(emit_field_prefix Yc7d Yc7c) /\
forallb(field_fits 608)Yc7d=true/\List.length Yc7d=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yc7e p:=Yc5N p||invokes_name(strlit "htr_bytes_list")p||
invokes_name(strlit "htr_pbytes")p||invokes_name(strlit "htr_withdrawal")p||invokes_name(strlit "htr_plist_chunks")p||
invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(YaG Yc7e QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc7f {F}(start:state 64 F)low:mapped start ->YaJ low(globals start) ->
forall p st,reached payload_hash_body start p st ->Yc7e p=true ->YaJ low(globals st).
Proof.
intros M Floor p st Path Mark;refine(Ym9 payload_hash_body start _(proj1 M)_ Yc7e payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Lemma Yc7g {F}(s t:state 64 F)hp ch pl n scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "ch")ch ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(Yc7b,s)=(None,t) ->Yc60 s t hp scratch(ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;change(Yc7L 320)with(increment(strlit "ch")(n2w 320))in Args;rewrite(Ybd _ _ _(n2w 320)Ch)in Args;destruct(eval s(Yc7a 16)),(eval s(Yc7a 24))as[val|]eqn:Read;try discriminate Args.
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w 24)P)Read)as C;rewrite Len in C;injection C as<-;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(Yh guestFn_htr_bytes_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(Yc7Z en z hp(ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite Yq;lia)Body)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yc7h {F}(start s t:state 64 F)ch pl scratch n ret:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->
evaluate(payload_extra_stage,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start Yc7c u/\evaluate(Yc7c,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(YaD Yc7b _ _ _ _ eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc7b s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc7f start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc7g s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YxT _ _ _ _ Call))as L.
destruct(Yc7U payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc7e;rewrite Mark;reflexivity)
Yc7d Good Yc7c z t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)
as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yq;lia.
Qed.
End QaIj.

Module QaIk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE.
Inductive payload_list:=Transactions|Withdrawals.
Definition Yc7i which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition Yc7j key:exp 64:=Cmp Less(loc "i")(loc key).
Definition Yc7k:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition Yc7l:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition Yc7m which:=match which with
|Transactions=>discard "htr_pbytes"[panLang.Load One Yc7k;panLang.Load One Yc7l;Yc5g]
|Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;Yc5g]end.
Definition Yc7n which:=Seq(Yc7m which)Yc5j.
Definition Yc7o which:=While(Yc7j(Yc7i which))(Yc7n which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with
|While(Cmp Less _(Var Local n))_=>if bool_decide(n=strlit key)then Some p else None
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q
|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end
|_=>None end.


Lemma Yc7p {F}(s:state 64 F)key j n w:j<=n ->n<=2^32 ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit key)(n2w n) ->eval s(Yc7j key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[Yc7j loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold Ye5 in*;
change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small in*by lia;lia.
Qed.
End QaIk.

Module QfS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID.
Definition Yc7q {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition Yqj(txs:word 64)j:=(txs+n2w(16*j+8))%w.
Definition Yc7r(mem:word 64->word_lab 64)txs n:=forall j,j<n ->exists bytes,bytes<=2^32/\mem(Yqj txs j)=panSem.Word(n2w bytes).
Lemma Yc7s {F}(s:state 64 F)txs j:Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->
eval s Yc7l=Some(ValWord(Yqj txs j)).
Proof.
intros T I;cbn[Yc7l loc eval extra.OPT_MMAP];rewrite T,I;
change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Yqj txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Yqj;rewrite N.mul_comm;reflexivity.
Qed.
Lemma Yc7t {F}(s t:state 64 F)src len dest hp out n scratch:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->Yc60 s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc64 en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc7u {F} which(s t:state 64 F)roots hp scratch j n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n roots<=w2n hp ->
Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
(which=Transactions ->exists txs,Ya s(strlit "txs")txs/\Yc7r(memory s)txs n) ->
evaluate(Yc7m which,s)=(None,t) ->Yc7q s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=Ygp roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,Ygp;rewrite word_mul_n2w,Yq by lia;lia. }
assert(De:eval s Yc5g=Some(ValWord dest))by(exact(Yus _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl)as(txs&T&Lengths);destruct(Lengths j Less)as(bytes&Bound&Cell).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yc7k)),(eval s(panLang.Load One Yc7l))as[val|]eqn:Read;try discriminate Args.
destruct(Yg0 _ _ _ Read)as(w& ->);pose proof(Ymk _ _ _ _(Yc7s s txs j T I)Read)as A;rewrite Cell in A;injection A as<-.
apply(Yc7t s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia)Run a ltac:(lia)Sep);left;lia.
- apply(Yc5e s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity)M H Hi De ltac:(lia)Run a ltac:(lia));left;lia.
Qed.
End QfS.

Module QaIl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS.
Definition Yc7v {F} which(s:state 64 F) (roots scratch:word 64)n:=which=Transactions ->
exists txs,Ya s(strlit "txs")txs/\w2n scratch+32<=w2n txs/\w2n txs+16*n<=w2n roots/\Yc7r(memory s)txs n.
Lemma Yc7w {F}(s t:state 64 F)roots scratch n txs:
w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->Yc7r(memory s)txs n ->
Yc7q s t roots scratch ->Yc7r(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less)as(bytes&Cap&Cell).
assert(A:w2n(Yqj txs j)=w2n txs+(16*j+8))by(unfold Yqj;apply Yq;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame(Yqj txs j)ltac:(lia)ltac:(right;lia));exact Cell].
Qed.
Theorem Yc7x {F} which(s t:state 64 F)roots scratch n:
mapped s ->YaJ(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->
Ya s(strlit "roots")roots ->Ya s(strlit(Yc7i which))(n2w n) ->Ya s(strlit "i")(n2w 0) ->
Yc7v which s roots scratch n ->evaluate(Yc7o which,s)=(None,t) ->Yc7q s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=Yc7o which).
assert(Obs:forall st,reached loop s(Yc7m which)st ->YaJ(w2n roots)(globals st) /\
FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(Ym9 loop s _(proj1 M)_ Yc7e payload_dynamic_writers ltac:(destruct which;reflexivity)
ltac:(destruct which;reflexivity)Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)loop s q y(proj1 M)ltac:(destruct which;reflexivity)Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Entries&_);rewrite(proj2(Yak _ _ Entries loop s _ _(proj1 M)ltac:(destruct which;reflexivity)Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->
Ya st(strlit "roots")roots ->Ya st(strlit(Yc7i which))(n2w n) ->Ya st(strlit "i")(n2w j) ->
Yc7v which st roots scratch n ->evaluate(loop,st)=(None,t) ->Yc7q st t roots scratch).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j<- Site Le Rs Ns Is Ts E.
set(g:=Yc7j(Yc7i which));set(body:=Yc7n which);
change(evaluate(While g body,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st g)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as<-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ body ltac:(destruct which;reflexivity)_ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(Yc7p st _ j n w Le Cap Is Ns G Nz)as Less.
destruct(Ya4 _ _ _ _ Step)as(u&Call&Increment).
assert(Here:reached loop s(Yc7m which)(dec_clock st))by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here)as((hp&H&Low&High) &Scratch).
pose proof(Yc7u which(dec_clock st)u roots hp scratch j n(path_mapped _ _ _ _ M Here)H High Low Rs Is Less Room Scratch Safe
ltac:(intro T;destruct(Ts T)as(ts&K&_&_&Sizes);exists ts;exact(conj K Sizes))Call)as Frame.
destruct(YcX _ _ _ _ Increment)as(x&V&Z);assert(Fz:Yc7q st z roots scratch)by(rewrite Z;exact Frame).
pose proof(YhS(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j)Is)as Inc.
pose proof(YhS(strlit(Yc7i which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n)Ns)as Count.
pose proof(YhS(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs)as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0)in Count,Roots.
assert(Tz:Yc7v which z roots scratch n).
{ intro T;destruct(Ts T)as(ts&K&Lo&Hi&Sizes);exists ts;split.
- pose proof(YhS(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K)as B;rewrite Step,(proj1 WORD_ADD_0)in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(Yc7w st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z)by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(IH(clock z)ltac:(lia)z(j+1)eq_refl Back ltac:(lia)Roots Count Inc Tz E)as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl(reached_root _ _)ltac:(lia)R Nw I Tx Run).
Qed.
End QaIl.

Module QaIm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO QfM Qft Qcs Qla Qlm QbN Qow Qex.
Import alignment.
Import QaHh QaHi QaHj QaFJ Qa6F Qk7 QaHm QaHq QaHr QaHp QaHs.
Lemma Yc7y {F}root(start s t:state 64 F)key e tail n hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(YrX _ _ _ _ _ root start s t ret At E)as(vs&pc&ls&sh&val&z&fin&Args&Look&_&Call&_&Here&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma Yc7z {F}root(start s t:state 64 F)key tail hp ret:
mapped s ->Yo s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yy b=Yy s/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(YrX _ _ _ _ _ root start s t ret At E)as(vs&pc&ls&sh&val&z&fin&Args&Look&_&Call&_&Here&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qtw.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QaIm.

Module QaIn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm.
Definition Yc80 key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition Yc81:=match Yc7c with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _ q)))))=>q|_=>panLang.Skip end.
Definition Yc82:=Seq(Yc7o Transactions)Yc81.
Definition Yc83:=Dec(strlit "i")One(panLang.Const(n2w 0))Yc82.
Definition Yc84:=DecCall(strlit "roots")One(strlit "alloc")[Yc80 "ntx"]Yc83.
Definition Yc85:=DecCall(strlit "m2")One(strlit "heap_mark")[]Yc84.
Example installed_tx_stage:Yc7c=Dec(strlit "txs")One(Yc7a 32)(Dec(strlit "ntx")One(Yc7a 40)Yc85).
Proof. reflexivity. Qed.
Lemma Yc86 {F}(s:state 64 F)key n:Ya s(strlit key)(n2w n) ->eval s(Yc80 key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yc80 loc eval extra.OPT_MMAP];rewrite N;
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma Yc87 {F}(s:state 64 F)pl off w v:Ya s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->
eval s(Yc7a off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(Yg0 _ _ _ Read)as(x& ->);pose proof(Ymk _ _ _ _(Ybd _ _ _(n2w off)P)Read)as Cell;
rewrite M in Cell;injection Cell as<-;reflexivity. Qed.
Lemma Yc88 {F} root(start s t:state 64 F)pl txs n ret:
reached root start Yc7c s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
evaluate(Yc7c,s)=(Some(panSem.Return ret),t) ->
exists b fin,reached root start Yc85 b/\evaluate(Yc85,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
Yy b=Yy s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(Yc02 _ _ _ _ root start s t ret Site E)as(v&z&Read&Here&Tail&End).
rewrite(Yc87 s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(Yc02 _ _ _ _ root start c z ret Here Tail)as(v2&fin&Read2&Inside&Body&End2);
rewrite(Yc87 c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End QaIn.

Module QaIo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn.
Theorem Yc89 {F}(start s t:state 64 F)hp scratch txs n ret:
mapped start ->reached payload_hash_body start Yc85 s ->Yo s hp ->w2n hp<=w2n Yz ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->
Ya s(strlit "txs")txs ->Ya s(strlit "ntx")(n2w n) ->Yc7r(memory s)txs n ->n<=2^32 ->
evaluate(Yc85,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start Yc81 u/\evaluate(Yc81,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
Ya u(strlit "roots")hp/\Ya u(strlit "ntx")(n2w n) /\Ya u(strlit "m2")hp/\w2n hp+32*n+32<=dimword 64/\
(forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya u k w) /\Yc7q s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(Yc7z payload_hash_body start s t(strlit "m2")Yc84 hp ret(path_mapped _ _ _ _ M Site)H Site E)
as(b&z&At&Mb&Lb&Db&Alloc&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Yc7y payload_hash_body start b z(strlit "roots")(Yc80 "ntx")Yc83(n*32+32)hp ret Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc86 b "ntx" n Nb)At Alloc)
as(c&z2&AtC&Mc&Lc&Mem&Next&Room&Limit&Index&End2).
destruct(Yc02 _ _ _ _ payload_hash_body start c z2 ret AtC Index)as(v&fin&Zero&Inside&Body&End3);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(Qay.Ydq(Yc7o Transactions)Yc81 en fin ret(fun x y v X=>YfQ(Yc7o Transactions)eq_refl x y _ X)Body)as(u&Loop&Tail).
assert(Here:reached payload_hash_body start(Yc7o Transactions)en)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached payload_hash_body start Yc81 u)by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya en(strlit "m2")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
assert(Me:memory en=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:YaJ(w2n hp)(globals en))by(exists(Yab hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(w2n_lt(Yab hp(n2w(n*32+32))))as Dim.
assert(Frame:Yc7q en u hp scratch).
{ destruct(N.eq_dec n 0)as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold Yc7o in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn[evaluate_body]in ZeroLoop.
assert(I0:Ya en(strlit "i")(n2w 0))by apply YaS.
cbn[Yc7j Yc7i loc eval]in ZeroLoop;rewrite I0,Ne in ZeroLoop;
injection ZeroLoop as<-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(Yc7x Transactions en u hp scratch n Mc Floor(eq_trans Key Sc)ltac:(lia)Cap ltac:(lia)R Ne(YaS _ _ _)
ltac:(intros _;exists txs;split;[apply Kept;congruence||discriminate|rewrite Me;auto])Loop). }
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya u k w).
{ intros k w Diff V;assert(Check:nested_stride k(Yc7o Transactions)=Some 0).
{ cbn[Yc7o Yc7n Yc7m Yc5j nested_stride break_free counter_effect];destruct(decide _);congruence||reflexivity. }
pose proof(YhS k _ 0 Check en w V)as B;rewrite Loop,(proj1 WORD_ADD_0)in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End QaIo.

Module QaIp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo.
Definition Yc8A which:=discard "htr_plist_chunks"[loc "roots";loc(Yc7i which);loc(Yc7i which);
Yc7L(match which with Transactions=>416|Withdrawals=>448 end)].
Definition Yc8B:=discard "heap_release"[loc "m2"].
Definition Yc8C:=skip_fields 2 Yc81.
Example installed_tx_finish:Yc81=Seq(Yc8A Transactions)(Seq Yc8B Yc8C).
Proof. reflexivity. Qed.
Lemma Yc8D {F}(s t:state 64 F)mark:code s=Yi ->Ya s(strlit "m2")mark ->
evaluate(Yc8B,s)=(None,t) ->memory t=memory s/\Yo t mark.
Proof.
intros C Mark E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "m2")=Some(ValWord mark))in Mark;rewrite Mark in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YaD(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u&Store&Ret).
rewrite(Ypb _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval loc set_locals locals ZIP MAP List.map]in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP(REVERSE[(strlit "m",ValWord mark)]) (strlit "m"))with(Some(ValWord mark))in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as<-|discriminate];split;[reflexivity|change(FLOOKUP(globals s|+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma Yc8E {F} which(start s t:state 64 F)ch scratch n mark ret tail:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start(Seq(Yc8A which)(Seq Yc8B tail))s ->Ya s(strlit "ch")ch ->
Ya s(strlit "m2")mark ->Ya s(strlit(Yc7i which))(n2w n) ->n<=2^32 ->
w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->
evaluate(Seq(Yc8A which)(Seq Yc8B tail),s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\
Yo u mark/\locals u=locals s/\Yc7q s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;
destruct(YaD(Yc8A which)_ _ _ _ eq_refl E)as(b&Call&End).
destruct(YaD Yc8B _ _ _ _ eq_refl End)as(u&Rel&Body).
assert(Here:reached payload_hash_body start(Yc8A which)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached payload_hash_body start tail u)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(Yc7f start _ M Floor _ _ Here ltac:(destruct which;reflexivity))as(hp&H&Low&Hi);destruct length_path_checks as(_&Keys&_);
pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608)by(destruct which;vm_compute;discriminate||congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off)by(apply Yq;lia).
pose proof(Yc62 s b(loc "roots")(loc(Yc7i which))(loc(Yc7i which))(Yc7L off)hp scratch(ch+n2w off)%w n(path_mapped _ _ _ _ M Here)H Hi(eq_trans Key Sc) (Ybd _ _ _(n2w off)Ch)Nw Cap Safe ltac:(lia)Call)as W.
pose proof(proj1(YxT _ _ _ _ Call))as L;destruct(Yc8D b u mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)(YP _ _(proj1 M)_ _ Here))ltac:(unfold Ya;rewrite L;exact Mark)Rel)as(Mem&Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(YxT _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia)Sep);left;lia.
Qed.
End QaIp.

Module QaIq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp.
Definition Yc8F(p:prog 64):=match p with Dec k _ _(Dec k2 _ _ _)=>bool_decide(k=strlit "txs") &&bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(YaG Yc8F QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc8G {F}(start s t:state 64 F)ch pl out txs n scratch ret:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start Yc7c s ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n ch ->Yc7r(memory s)txs n ->n<=2^32 ->w2n ch+608<=dimword 64 ->
evaluate(Yc7c,s)=(Some(panSem.Return ret),t) ->
exists u fin hp,reached payload_hash_body start Yc8C u/\evaluate(Yc8C,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
Yo u hp/\w2n ch<=w2n hp<=w2n Yz/\Ya u(strlit "ch")ch/\Ya u(strlit "out")out/\Ya u(strlit "pl")pl/\
Ya u(strlit "m2")hp/\Yc7q s u ch scratch.
Proof.
intros M Floor Sc At Ch O P Tx Count Safe Low Fit Sizes Cap ChFit E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Ym9 payload_hash_body start _(proj1 M)_ Yc8F tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(Yc88 payload_hash_body start s t pl txs n ret At P Tx Count E)as(b&z&Inside&Run&End&Data&Btx&Bn&Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
destruct(Yc89 start b z hp scratch txs n ret M Inside Hb Hi Sc Safe Low ltac:(lia)Btx Bn
ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Sizes)Cap Run)as(v&fin&Here&Body&End2&_&Nv&Mark&_&Kv&W).
rewrite installed_tx_finish in Here,Body.
assert(Kept:forall k w,k<>strlit "m2" ->k<>strlit "roots" ->k<>strlit "i" ->k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya v k w)
by(intros;apply Kv;auto;apply Kb;auto).
assert(Cv:Ya v(strlit "ch")ch)by(apply Kept;congruence||discriminate).
destruct(Yc8E Transactions start v fin ch scratch n hp ret Yc8C M Floor Sc Here Cv Mark Nv Cap ChFit Safe Body)
as(u&Next&Tail&Hp&L&W2).
exists u,fin,hp;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|];split;[exact Hp|];split;[lia|].
split;[unfold Ya;rewrite L;exact Cv|];split;[unfold Ya;rewrite L;apply Kept;congruence||discriminate|];
split;[unfold Ya;rewrite L;apply Kept;congruence||discriminate|];split;[unfold Ya;rewrite L;exact Mark|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaIq.

Module QaIr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq.
Definition Yc8H:prog 64:=panLang.Call(Some(Some(Local,strlit "roots"),None))(strlit "alloc")[Yc80 "nwd"].
Definition Yc8I:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition Yc8J:=match Yc8C with Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition Yc8K:=skip_fields 2 Yc8J.
Definition Yc8L:=Seq Yc8H(Seq Yc8I(Seq(Yc7o Withdrawals)Yc8J)).
Example installed_wd_stages:Yc8C=Dec(strlit "wd")One(Yc7a 48)(Dec(strlit "nwd")One(Yc7a 56)Yc8L) /\
Yc8J=Seq(Yc8A Withdrawals)(Seq Yc8B Yc8K).
Proof. split;reflexivity. Qed.
Lemma Yc8M {F}(s t:state 64 F):evaluate(Yc8H,s)=(None,t) ->
exists vs pc ls sh v z,extra.OPT_MMAP(eval s)[Yc80 "nwd"]=Some vs/\lookup_code(code s)(strlit "alloc")vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_var(strlit "roots")v(set_locals(locals s)z).
Proof. intro E;rewrite evaluate_eqn in E;cbn[Yc8H evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma Yc8N {F}(s t:state 64 F)hp n:code s=Yi ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "nwd")(n2w n) ->n<=2^32 ->evaluate(Yc8H,s)=(None,t) ->
locals t=locals s|+(strlit "roots",ValWord hp) /\memory t=memory s/\YaJ(w2n hp)(globals t) /\w2n hp+32*n+32<=dimword 64.
Proof.
intros C H Fit Count Cap E;destruct(Yc8M _ _ E)as(vs&pc&ls&sh&v&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc86 s "nwd" n Count)in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?b)=_=>destruct(YdT b z(n2w(n*32+32))v C eq_refl Run)as(ptr&Ptr&Room&Hi& -> &Mem&G)end.
change(Yo s ptr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
split;[reflexivity|split;[exact Mem|]];split.
- exists(Yab hp(n2w(n*32+32)));split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w(n*32+32)))));rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
- pose proof(w2n_lt(Yab hp(n2w(n*32+32))));lia.
Qed.
End QaIr.

Module QaIs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr.
Theorem Yc8O {F}(start s t:state 64 F)hp ch pl out scratch n ret:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start Yc8C s ->Yo s hp ->w2n ch<=w2n hp<=w2n Yz ->
Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->Ya s(strlit "m2")hp ->
memory s(pl+n2w 56)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->
evaluate(Yc8C,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start Yc8K u/\evaluate(Yc8K,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
Ya u(strlit "ch")ch/\Ya u(strlit "pl")pl/\Ya u(strlit "out")out/\Yc7q s u ch scratch.
Proof.
intros M Floor Sc Site H Range Ch P O Mark Len Cap Safe Fit E;destruct installed_wd_stages as(Shape&Last);rewrite Shape in Site,E.
destruct(Yc02 _ _ _ _ payload_hash_body start s t ret Site E)as(v&z&_&At&Tail&End).
set(b:=set_var(strlit "wd")v s)in*;assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(Yc02 _ _ _ _ payload_hash_body start b z ret At Tail)as(x&fin&Read&Here&Body&End2).
rewrite(Yc87 b pl 56(n2w n)x Pb Len Read)in*.
set(c:=set_var(strlit "nwd")(ValWord(n2w n))b)in*.
destruct(YaD Yc8H _ _ _ _ eq_refl Body)as(d&Alloc&Part).
destruct(YaD Yc8I _ _ _ _ eq_refl Part)as(e&Zero&Part2).
destruct(Qay.Ydq(Yc7o Withdrawals)_ _ _ _(fun x y v X=>YfQ(Yc7o Withdrawals)eq_refl x y _ X)Part2)as(f&Loop&After).
destruct(Yc8N c d hp n(YP _ _(proj1 M)_ _ Here)H(proj2 Range) (YaS _ _ _)Cap Alloc)as(L&Mem&ArenaFloor&Size).
destruct(YcX _ _ _ _ Zero)as(i0&Ev& ->);injection Ev as<-;set(en:=set_var(strlit "i")(ValWord(n2w 0))d)in*.
assert(Al:reached payload_hash_body start(Seq(Yc7o Withdrawals)Yc8J)en)
by(eapply reached_child;[eapply reached_child;[exact Here|apply seq_right_run;exact Alloc]|apply seq_right_run;exact Zero]).
assert(Alp:reached payload_hash_body start(Yc7o Withdrawals)en)by(eapply reached_child;[exact Al|apply seq_left_run]).
assert(Back:reached payload_hash_body start Yc8J f)by(eapply reached_child;[exact Al|apply seq_right_run;exact Loop]).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Alp))as Key.
assert(Nen:Ya en(strlit "nwd")(n2w n))by(unfold en,c,b,Ya;cbn[set_var set_locals locals];rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ren:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yc7x Withdrawals en f hp scratch n(path_mapped _ _ _ _ M Alp)ArenaFloor(eq_trans Key Sc)Safe Cap ltac:(lia)Ren Nen(YaS _ _ _)ltac:(discriminate)Loop)as W.
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya f k w).
{ intros k w Diff V;assert(B:nested_stride k(Yc7o Withdrawals)=Some 0)by(cbn[Yc7o Yc7n Yc7m Yc5j nested_stride break_free counter_effect];destruct(decide _);congruence||reflexivity).
pose proof(YhS k _ 0 B en w V)as Fw;rewrite Loop,(proj1 WORD_ADD_0)in Fw;exact Fw. }
assert(K:forall k w,k<>strlit "i" ->k<>strlit "roots" ->k<>strlit "nwd" ->k<>strlit "wd" ->Ya s k w ->Ya f k w).
{ intros k w Ki Kr Kn Kw X;apply Save;[exact Ki|];unfold en,Ya;cbn[set_var set_locals locals];rewrite L;unfold c,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact X. }
rewrite Last in Back,After;destruct(Yc8E Withdrawals start f fin ch scratch n hp ret Yc8K M Floor Sc Back
ltac:(apply K;congruence||discriminate)ltac:(apply K;congruence||discriminate) (Save(strlit "nwd") (n2w n)ltac:(discriminate)Nen)Cap Fit Safe After)
as(u&Next&Body2&_&Lu&W2).
exists u,fin;split;[exact Next|];split;[exact Body2|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|];split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|];
split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep);change(memory d a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaIs.

Module QaIt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs.
Definition Yc8P:=discard "htr_pbytes"[Yc7a 64;Yc7a 72;Yc7L 544].
Definition Yc8Q:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 19);loc "out"].
Definition Yc8R:=quote_fields Yc8K.
Definition Yc8S:=quote_fields(skip_fields 3 Yc8K).
Definition Yc8T:=emit_field_prefix Yc8S(Seq Yc8Q release_return).
Example payload_last_shape:Yc8K=emit_field_prefix Yc8R(Seq Yc8P Yc8T) /\
forallb(field_fits 608)Yc8R=true/\forallb(field_fits 608)Yc8S=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc8U {F}(start s t:state 64 F)ch ops tail ret:
mapped start ->YaJ(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->forallb(field_fits 608)ops=true ->
Ya s(strlit "ch")ch ->reached payload_hash_body start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M F0 Fit Test;refine(Yc7U _ _ _ _ M Fit _ ops Test tail s t ret);
intros p st Path Mark;apply(Yc7f start _ M F0 _ _ Path);unfold Yc7e;rewrite Mark;reflexivity.
Qed.
Lemma Yc8V {F}(s t:state 64 F)hp out:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yc8Q,s)=(None,t) ->Yc4T s t hp out.
Proof.
intros M H Hi O Fit E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc73 en z hp out 19 rv M H Hi _ _ ltac:(lia)Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yc8W {F}(start s t:state 64 F)ch pl out scratch n ret:
mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start Yc8K s ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
w2n pl+136<=w2n ch ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
memory s(pl+n2w 72)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(Yc8K,s)=(Some(panSem.Return ret),t) ->Yc60 s t ch scratch out.
Proof.
intros M Floor Sc At Ch P O Gap Fit Safe Room Len Cap E;destruct payload_last_shape as(Shape&Before&After);rewrite Shape in At,E.
destruct(Yc8U start s t ch Yc8R _ ret M Floor Fit Before Ch At E)as(b&Sb&B&Lb&W1).
destruct(YaD Yc8P _ _ _ _ eq_refl B)as(z&Bal&Tail).
assert(Here:reached payload_hash_body start Yc8P b)by(eapply reached_child;[exact Sb|apply seq_left_run]).
assert(Next:reached payload_hash_body start Yc8T z)by(eapply reached_child;[exact Sb|apply seq_right_run;exact Bal]).
destruct(Yc7f start _ M Floor _ _ Here eq_refl)as(hp&H&Lo&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yak _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(proj1(YxT _ _ _ _ Bal))as Lz;assert(Cb:Ya b(strlit "ch")ch)by(unfold Ya;rewrite Lb;exact Ch).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
destruct(YbC _ _ _ _ _ Bal Logic.I)as(vs&pc&ls&rt&rv&zz&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval b(Yc7a 64)),(eval b(Yc7a 72))as[val|]eqn:Read;try discriminate Args.
rewrite(Yc87 b pl 72(n2w n)val Pb ltac:(rewrite(W1(pl+n2w 72)%w ltac:(rewrite Yq;lia));exact Len)Read)in Read.
assert(D:w2n(ch+n2w 544)%w=w2n ch+544)by(apply Yq;lia).
pose proof(Yc7t b z _ _ _ hp(ch+n2w 544)%w n scratch(path_mapped _ _ _ _ M Here)H Hi(Ybd _ _ _(n2w 544)Cb)
Read Cap(eq_trans Key Sc)Safe ltac:(lia)Bal)as W2.
destruct(Yc8U start z t ch Yc8S _ ret M Floor Fit After ltac:(unfold Ya;rewrite Lz;exact Cb)Next Tail)as(f&Sf&Finish&Lf&W3).
destruct(YaD Yc8Q _ _ _ _ eq_refl Finish)as(y&Hash&Close).
destruct(YaD Yc4t _ _ _ _ eq_refl Close)as(last&Release&Done).
assert(EndSite:reached payload_hash_body start Yc8Q f)by(eapply reached_child;[exact Sf|apply seq_left_run]).
destruct(Yc7f start _ M Floor _ _ EndSite eq_refl)as(hpf&Hf&Low&High).
pose proof(Yc8V f y hpf out(path_mapped _ _ _ _ M EndSite)Hf High ltac:(unfold Ya;rewrite Lf,Lz,Lb;exact O)Room Hash)as W4.
intros a Old Sep Outside;rewrite(Ypb _ _ _ Done);change(memory last a=memory s a);
rewrite(Yc4v y last(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YP _ _(proj1 M)_ _ EndSite))Release).
rewrite(W4 a ltac:(lia)Outside),(W3 a Old),(W2 a ltac:(lia)Sep ltac:(left;lia));exact(W1 a Old).
Qed.
End QaIt.

Module QaIu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj.
Definition Yc8X:=Yc5S(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body.


Theorem Yc8Y {F}(s t:state 64 F)hp pl out scratch n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body s Yc7c u/\evaluate(Yc7c,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\
Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(Yc02(strlit "raw")One(Yc7a 0)Yc8X payload_hash_body s s t ret(reached_root _ _)Run)
as(v&z&_&Site&Alloc&End).
set(b:=set_var(strlit "raw")v s)in*.
destruct(Yc7F b z(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body hp 608 ret
M H Hi ltac:(vm_compute;reflexivity)ltac:(intro;reflexivity)Alloc)as(c&fin&Here&Ch&Vars&Fit&Mem&Body&End2).
assert(At:reached payload_hash_body s payload_chunks_body c)by(exact(Qaa.Yn _ _ _ _ _ _ Site Here)).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Yc7V s c fin hp ret M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yq;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(Yc7h s x fin hp pl scratch n ret M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)
ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&Next&Tail&Lu&W).
exists u,fin;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros a Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End QaIu.

Module QaIv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu.
Definition Yc8Z(mem:word 64->word_lab 64)pl off:=exists n,n<=2^32/\mem(pl+n2w off)%w=panSem.Word(n2w n).
Definition Yc8a(mem:word 64->word_lab 64)(pl hp scratch:word 64):=
w2n scratch+32<=w2n pl/\w2n pl+136<=w2n hp/\Yc8Z mem pl 24/\Yc8Z mem pl 56/\Yc8Z mem pl 72/\
exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs/\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32/\
(0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp/\Yc7r mem txs ntx.
Lemma Yc8b {F}(s t:state 64 F)hp scratch pl off:w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->off+8<=136 ->
Yc7q s t hp scratch ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w.
Proof. intros Low Gap Off Frame;assert(A:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yq;pose proof(w2n_lt hp);lia);apply Frame;[lia|right;lia]. Qed.
Theorem Yc8c {F}(s t:state 64 F)hp pl out scratch ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
Yc8a(memory s)pl hp scratch ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->Yc60 s t hp scratch out.
Proof.
intros M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &
txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Yc8Y s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b&t1&At&Body&End&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc8b s b hp scratch pl)as Cell1.
destruct(Yc8G s b t1 hp pl out txs ntx scratch ret M Floor Sc At Ch Ob Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)
Safe TLow TFit ltac:(destruct(N.eq_dec ntx 0)as[->|Pos];[intros j J;lia|exact(Yc7w s b hp scratch ntx txs(TLow ltac:(lia))TFit Sizes W1)])TCap ChFit Body)
as(c&t2&roots&Next&Withdraw&End2&Hr&Range&Cc&Oc&Pc&Mark&W2).
assert(Wc:Yc7q s c hp scratch)by(intros a Old Sep;exact(eq_trans(W2 a Old Sep)(W1 a Old Sep))).
destruct(Yc8O s c t2 roots hp pl out scratch nwd ret M Floor Sc Next Hr Range Cc Pc Oc Mark
ltac:(rewrite(Yc8b s c hp scratch pl 56 Low Gap ltac:(lia)Wc);exact WCount)WCap Safe ChFit Withdraw)
as(u&fin&Here&Tail&End3&Cu&Pu&Ou&W3).
assert(Wu:Yc7q s u hp scratch)by(intros a Old Sep;exact(eq_trans(W3 a Old Sep)(Wc a Old Sep))).
pose proof(Yc8W s u fin hp pl out scratch bal ret M Floor Sc Here Cu Pu Ou Gap ChFit Safe Room
ltac:(rewrite(Yc8b s u hp scratch pl 72 Low Gap ltac:(lia)Wu);exact BCount)BCap Tail)as Last.
intros a Old Sep D;rewrite End,End2,End3,(Last a Old Sep D);exact(Wu a Old Sep).
Qed.
End QaIv.

Module QaIw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg.
Definition Yc8d p:=invokes_name(strlit "htr_plist_chunks")p||invokes_name(strlit "htr_requests")p||Yc4i p.
Example payload_digest_writers:forallb(YaG Yc8d QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc8e {F}(start:state 64 F)ch scratch:
mapped start ->Yo start ch ->w2n ch<=w2n Yz ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
forall p st,reached Y9s start p st ->Yc8d p=true ->
YaJ(w2n ch)(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intros M H Hi Sc p st Path Mark;split.
- refine(Ym9 Y9s start _(proj1 M)_ Yc8d payload_digest_writers eq_refl eq_refl _ p st Path Mark).
+intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Y9s start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
+exists ch;split;[exact H|lia].
- destruct length_path_checks as(_&Keys&_);rewrite(proj2(Yak _ _ Keys Y9s start p st(proj1 M)eq_refl Path));exact Sc.
Qed.
Theorem Yc8f {F}(start s t:state 64 F)ch si rq out scratch n ret:
mapped start ->Yo start ch ->w2n ch<=w2n Yz ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached Y9s start Yc7P s ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->
w2n scratch+32<=w2n si ->w2n scratch+32<=w2n rq ->w2n si+40<=w2n ch ->w2n rq+80<=w2n ch ->
w2n ch+128<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
memory s(si+n2w 32)%w=panSem.Word rq ->Yc6j(memory s)rq ->
evaluate(Yc7P,s)=(Some(panSem.Return ret),t) ->Yc60 s t ch scratch out.
Proof.
intros M Hp Hlim Sc Site Si Ch Out Ss Sr SiFit RqFit ChFit Safe Count Cap Ptr Table E.
destruct(YaD Yc7M _ _ _ _ eq_refl E)as(u&V&Rest).
destruct(YaD Yc7N _ _ _ _ eq_refl Rest)as(b&Copy&End).
destruct(YaD Yc7O _ _ _ _ eq_refl End)as(y&Hash&Merge).
destruct(YaD Yc4s _ _ _ _ eq_refl Merge)as(z&Root&Tail).
destruct(YaD Yc4t _ _ _ _ eq_refl Tail)as(last&Release&Done).
assert(Av:reached Y9s start Yc7M s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Au:reached Y9s start(Seq Yc7N(Seq Yc7O Yc4u))u)
by(eapply reached_child;[exact Site|apply seq_right_run;exact V]).
assert(Ab:reached Y9s start(Seq Yc7O Yc4u)b)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Copy]).
assert(Ah:reached Y9s start Yc7O b)by(eapply reached_child;[exact Ab|apply seq_left_run]).
assert(Ar:reached Y9s start Yc4s y)
by(eapply reached_child;[eapply reached_child;[exact Ab|apply seq_right_run;exact Hash]|apply seq_left_run]).
pose proof(Yc8e start ch scratch M Hp Hlim Sc)as Obs.
destruct(Obs _ _ Av eq_refl)as((hv&Hv&Lv&HighV) &Sv);
destruct(Obs _ _ Ah eq_refl)as((hh&Hh&Lh&HighH) &Sh);
destruct(Obs _ _ Ar eq_refl)as((hr&Hr&Lr&HighR) &_).
pose proof(Yc7S s u si ch hv scratch n(path_mapped _ _ _ _ M Av)Hv HighV Sv Si Ch Count Cap ltac:(lia)ChFit V)as Fv.
assert(Slots:forall off,off<=96 ->w2n(ch+n2w off)%w=w2n ch+off)by(intros;apply Yq;lia).
assert(S32:w2n(si+n2w 32)%w=w2n si+32)by(apply Yq;lia).
pose proof(proj1(YxT _ _ _ _ V))as Lu;pose proof(proj1(YxT _ _ _ _ Copy))as Lb;pose proof(proj1(YxT _ _ _ _ Hash))as Ly.
assert(Chu:Ya u(strlit "ch")ch)by(unfold Ya;rewrite Lu;exact Ch).
pose proof(Qex.copy_call_range u b(Yc7L 64)(Yc7K 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32
(YP _ _(proj1 M)_ _ Au)(Ybd _ _ _ _ Chu)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Slots by lia;lia)Copy)as Fc.
assert(Tu:Yc6j(memory u)rq)by(eapply(Yc7J s u hv scratch(ch+n2w 32)%w rq Table Sr);[lia|left;rewrite Slots by lia;lia|exact Fv]).
assert(Tb:Yc6j(memory b)rq).
{ apply(Yc7I _ _ _ Tu);intros off Sel;assert(K:off+8<=80)by(destruct Sel as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
apply Fc;left;rewrite Slots by lia;rewrite Yq;lia. }
assert(Pb:memory b(si+n2w 32)%w=panSem.Word rq).
{ rewrite(Fc(si+n2w 32)%w ltac:(left;rewrite Slots by lia;lia)),(Fv(si+n2w 32)%w ltac:(lia)ltac:(right;lia)ltac:(left;rewrite Slots by lia;lia));exact Ptr. }
pose proof(Yc7T b y si ch hh rq scratch(path_mapped _ _ _ _ M Ah)Hh HighH Sh
ltac:(unfold Ya;rewrite Lb,Lu;exact Si)ltac:(unfold Ya;rewrite Lb;exact Chu)Pb Sr ltac:(lia)ChFit Tb Hash)as Fh.
assert(Oy:Ya y(strlit "out")out)by(unfold Ya;rewrite Ly,Lb,Lu;exact Out).
pose proof(Yc4j y z(loc "ch")(panLang.Const(n2w 4))(panLang.Const(n2w 4))(loc "out")hr out 4
(YP _ _(proj1 M)_ _ Ar)Hr HighR Oy eq_refl ltac:(change(4<=288230376151711744);lia)Safe Root)as Fr.
intros a Old Sep Outside;rewrite(Ypb _ _ _ Done);change(memory last a=memory s a);
rewrite(Yc4v z last(eq_trans(evaluate_code_invariant _ _ _ _ Root)(YP _ _(proj1 M)_ _ Ar))Release).
rewrite(Fr a ltac:(lia)Outside),(Fh a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)),(Fc a ltac:(left;rewrite Slots by lia;lia)).
exact(Fv a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)).
Qed.
End QaIw.

Module QaIx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2.
Definition Yc8g:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "first");Cmp Lower(loc "len")(loc "o");Cmp Lower(loc "o")(loc "prev")]).
Lemma Yc8h {F}(s t:state 64 F)curr first len prev:
code s=Yi ->Ya s(strlit "o")curr ->Ya s(strlit "first")first ->Ya s(strlit "len")len ->Ya s(strlit "prev")prev ->
evaluate(Ybxt,s)=(None,t) ->w2n prev<=w2n curr<=w2n len/\t=s.
Proof.
intros C O A L P E;destruct(YWp s t Yc8g(n2w 23)C E)as(G& ->);split;[|reflexivity].
cbn[Yc8g loc eval extra.OPT_MMAP]in G;rewrite O,A,L,P in G;cbn[asm.word_cmp ValWord]in G;rewrite !word_lo_w2n in G.
destruct(N.ltb_spec(w2n curr)(w2n first)),(N.ltb_spec(w2n len)(w2n curr)),(N.ltb_spec(w2n curr)(w2n prev));try discriminate G;lia.
Qed.
Lemma Yc8i arr j:((arr-n2w 8)+n2w((j+1)*16))%w=Yqj arr j.
Proof. unfold Yqj;rewrite<-!word_add_n2w,<-!word_mul_n2w;stack_removeProof.wring. Qed.
Lemma Yc8j {F}(s t:state 64 F)key high low arr j hi lo:
Ya s(strlit "arr")arr ->Ya s key(n2w(j+1)) ->Ya s(strlit high)hi ->Ya s(strlit low)lo ->w2n lo<=w2n hi ->
evaluate(panLang.Store(Ybxk key)(Op Sub[loc high;loc low]),s)=(None,t) ->
memory t(Yqj arr j)=panSem.Word(n2w(w2n hi-w2n lo)) /\
forall x,x<>Yqj arr j ->memory t x=memory s x.
Proof.
intros A I H L Mono E;pose proof(Ybxl s key arr(j+1)A I)as Addr;rewrite Yc8i in Addr.
assert(V:eval s(Op Sub[loc high;loc low])=Some(ValWord(hi-lo)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite H,L;reflexivity).
destruct(YbH _ _ _ _ _ _ Addr V E)as(_&W&Frame);split;[rewrite<- (word_sub_w2n hi lo ltac:(apply WORD_LS;exact Mono)),n2w_w2n;exact W|exact Frame].
Qed.
Lemma Yc8k {F}(s:state 64 F)j:j<1073741824 ->Ya s(strlit "i")(n2w(j+1)) ->
eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1)).
Proof.
intros Small I;cbn[eval loc];rewrite I;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia].
Qed.
Lemma Yc8l {F}(s t:state 64 F)arr j prev curr(len:word 64):
Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->
w2n prev<=w2n curr<=w2n len ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->Yc7r(memory s)arr(j-1) ->
evaluate(Ybxr,s)=(None,t) ->Yc7r(memory t)arr j.
Proof.
intros A I O P Bounds Cap Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia).
rewrite J in I;unfold Ybxr in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8k s k ltac:(lia)I)in E.
change(evaluate(Ybxq,s)=(None,t))in E.
destruct(Yc8j s t(strlit "i") "o" "prev" arr k curr prev A I O P(proj1 Bounds)E)as(W&Frame).
intros h H;destruct(N.eq_dec h k)as[->|Ne];[exists(w2n curr-w2n prev);split;[lia|exact W]|].
destruct(Old h ltac:(lia))as(b&B&Read);exists b;split;[exact B|rewrite Frame;[exact Read|]].
intro Eq;apply(f_equal w2n)in Eq;unfold Yqj in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QaIx.

Module QaIy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx.
Theorem Yc8m {F}(s t:state 64 F)arr p len first prev j:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->Yc7r(memory s)arr(j-1) ->
evaluate(split_row,s)=(None,t) ->Yc7r(memory t)arr j/\exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite Ybxv in E.
destruct(YdU _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yw9 _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaS.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya4 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc8h b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L)
(K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya4 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(Yc8l b z arr j prev curr len(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O
(K(strlit "prev")_ ltac:(discriminate)Pr)Range Cap Limit ltac:(lia)Old Maybe)as Sizes.
assert(Kept:forall key w,QaP.framed key Ybxr=true ->Ya b key w ->Ya z key w)
by(intros key w Test V;unfold Ya;rewrite(QaP.Ybk _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya4 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yus z(strlit "arr")(strlit "i")arr(n2w j)16
(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbH _ _ _ _ _ _ Addr(Y2h z "p" "o" p curr Pz Oz)Ptr)as(_&_&Frame).
destruct(Ya4 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(YcX _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(YcX _ _ _ _ Inc)as(iv&_& ->);split.
- intros k B;destruct(Sizes k B)as(n&Nc&Cell);exists n;split;[exact Nc|];change(memory y(Yqj arr k)=panSem.Word(n2w n)).
rewrite Frame;[exact Cell|];intro Eq;apply(f_equal w2n)in Eq;unfold Yqj,Ygp in Eq;rewrite word_mul_n2w,!Yq in Eq by lia;lia.
- exists curr;split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|lia].
Qed.
End QaIy.

Module QaIz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy.
Lemma Yc8n {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s YTS=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I N Le Small;cbn[YTS loc eval];rewrite I,N;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Yc8o {F} arr p len first n:forall(s t:state 64 F)j prev,
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->
Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->Yc7r(memory s)arr(j-1) ->
evaluate(While YTS split_row,s)=(None,t) ->Yc7r(memory t)arr(n-1) /\exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8n s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Yc8m(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(Sizes&last&Prev&Last).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaP.framed key split_row=true ->Ya s key w ->Ya u key w)
by(intros key w Good V;unfold Ya;rewrite(QaP.Ybk _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhS(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)
(K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit
(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)E).
Qed.
End QaIz.

Module QaJ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy QaIz QaGL.
Definition Yc8p arr n:=panSem.RStruct[ValWord arr;ValWord(n2w n:word 64)].
Theorem Yc8q {F}(s t:state 64 F)arr p len first n ret:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ybxp,s)=(Some(panSem.Return ret),t) ->
ret=Yc8p arr n/\Yc7r(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite Yby2 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)
by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(Qay.Ydq(While YTS split_row)_ _ _ _(fun st fin r X=>YfQ(While YTS split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(Yc8o arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)
Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaS)
ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)Loop)as(Sizes&last&Prev&Bound).
assert(Ku:forall key w,QaP.framed key(While YTS split_row)=true ->Ya b key w ->Ya u key w)
by(intros key w Good H;unfold Ya;rewrite(QaP.Ybk _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcO _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybj _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Yby1 evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(Yc7r(memory y)arr n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
destruct(Yc8j u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W&Frame).
intros j J;destruct(N.eq_dec j k)as[->|Ne];[exists(w2n len-w2n last);split;[lia|exact W]|].
destruct(Sizes j ltac:(lia))as(bytes&SmallB&Read);exists bytes;split;[exact SmallB|rewrite Frame;[exact Read|]].
intro D;apply(f_equal w2n)in D;unfold Yqj in D;rewrite !Yq in D by lia;lia.
Qed.
End QaJ0.

Module QaJ1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Theorem Yc8r {F}(s t:state 64 F)hp p len first n ret:mapped s ->
Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->
ret=Yc8p hp n/\Yc7r(memory t)hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yo s arr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yab hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YQ _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yab hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Yc8q b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P)
(K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yab hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YvW F(strlit "heap_ptr")4)Ybxp eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaJ1.

Module QaJ2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Definition Yc8s(p:prog 64):=match p with Seq q _=>q|_=>panLang.Skip end.
Definition Yc8t:=panLang.Shift Lsr(loc "first")(panLang.Const(n2w 2)):exp 64.
Lemma Yc8u {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(Yby6,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824/\ret=Yc8p hp n/\Yc7r(memory t)hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaD(Yc8s Yby6)Ybxc _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YWp s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One Ybxd Ybxe _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaD(Yc8s Ybxe) (Dec(strlit "count")One Yc8t Ybxf)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YWp b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[Yc8t loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaD(Yc8s Ybxf)Ybxg _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YWp c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(Yc8r c fin hp p len first(w2n cnt)ret M H Hi
(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)
ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Cap Alloc).
Qed.
Theorem Yc8v {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(Ybxb,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=Yc8p arr n/\n<1073741824/\Yc7r(memory t)arr n/\(0<n ->arr=hp) /\YaJ(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq Yby5 Yby6,s)=(Some(panSem.Return ret),t))in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Yby5 s)in E;change Yby5 with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with
|(None,u)=>evaluate(Yby6,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yz);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yby6,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Yc8u s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
End QaJ2.

Module QaJ3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Import QaJ2 QaGQ.
Definition Yc8w:=match YbyP with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yc8x:exp 64:=Op Add[loc "p";loc "o_txs"].
Definition Yc8y:exp 64:=Op Sub[loc "o_wd";loc "o_txs"].
Example payload_split_instruction:YbyP=DecCall(strlit "txs")(Comb[One;One])(strlit "ssz_split_var_list")
[Yc8x;Yc8y;panLang.Const(n2w 9223372036854775807)]Yc8w.
Proof. reflexivity. Qed.
Lemma Yc8z(a l lim:word 64)pc ls rt:lookup_code Yi(strlit "ssz_split_var_list")[ValWord a;ValWord l;ValWord lim]=Some(pc,(ls,rt)) ->pc=Ybxb/\ ls=(FEMPTY|+ (strlit "p",ValWord a) |+ (strlit "len",ValWord l) |+ (strlit "lim",ValWord lim)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxb,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem Yc90 {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->
evaluate(YbyP,s)=(Some(panSem.Return out),t) ->
exists arr n(b last:state 64 F),n<1073741824/\Yc7r(memory b)arr n/\(0<n ->arr=hp) /\
YaJ(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Yc8p arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\
(forall start,mapped start ->reached QG.entry_call start YbyP s ->8<=w2n hp ->
Ybxm s b hp) /\
evaluate(Yc8w,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc8x;Yc8y;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc8x Yc8y loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc8z _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yc8v en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr&n& -> &Small&Sizes&Where&Heap)end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YQ _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start Ybxb st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(Yby8 start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End QaJ3.

Module QaJ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qis Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QaHb QaHe Qfq QaHc QaHd Ql3 QcY QfO Qft Qcs Qla Qlm QbN QaHf QaH7 Qa1B QaHu QfM QcG Qdn QaHv QaHx QaHy Qa06 QaI4 QaHl QaHg Qow QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qhm Qjm QaIE QaHm QtG QdY QaIG QaIH QaIJ QaII QaIK QaIN QW8 Qa00 QaGS QaGT QaGU.

Import QaIP Qip Qay QaIQ QaGV Qk7 QaG QaGf QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QbW Qat QaE QaIk QaID QfS QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgs QWX QX2 QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Import QaJ2 QaGQ QaJ3.
Definition Yc91:=match Yc8w with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Yc92 {F}(s t:state 64 F)pl arr n out:Ya s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(Yc8p arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->Yc7r(memory s)arr n ->
evaluate(Yc8w,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr/\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\Yc7r(memory u)arr n/\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s/\globals u=globals s/\
evaluate(Yc91,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcO _ _ _ _ _ _ E)as(b&Put&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(u&Save&End).
destruct(Ybj _ _ _ _ Put)as(Lb&Gb);destruct(Ybj _ _ _ _ Save)as(Lu&Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbH s b _ _ _ _(Ybd s(strlit "pl")pl(n2w 32)P)F0 Put)as(_&W0&R0).
destruct(YbH b u _ _ _ _(Ybd b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_&W1&R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
intros j J;destruct(Sizes j J)as(bytes&Bound&V);exists bytes;split;[exact Bound|rewrite Frame;[exact V| |]];
intro Eq;apply(f_equal w2n)in Eq;unfold Yqj in Eq;rewrite !Yq in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End QaJ4.

Module QaJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaIO QW8 QaJ4 QaJ3 QaZ Qay Qb7 QaIQ QaGV Qhm Qa00 QaGS.
Theorem Yc93 {F}(s t:state 64 F)offs len extra tx wd bal ret:
code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 540) ->Ya s(strlit "len")len ->
Ya s(strlit "n")(n2w 4) ->
memory s(Ygp offs(n2w 0)8)=panSem.Word extra ->memory s(Ygp offs(n2w 1)8)=panSem.Word tx ->
memory s(Ygp offs(n2w 2)8)=panSem.Word wd ->memory s(Ygp offs(n2w 3)8)=panSem.Word bal ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
w2n extra<=w2n tx/\w2n tx<=w2n wd/\w2n wd<=w2n bal/\w2n bal<=w2n len.
Proof.
intros C O X L Count E0 E1 E2 E3 E.
assert(Next:forall k a b,k+1<4 ->memory s(Ygp offs(n2w k)8)=panSem.Word a ->
memory s(Ygp offs(n2w(k+1))8)=panSem.Word b ->w2n a<=w2n b).
{ intros k a b K A B;destruct(Yc6I s t offs(n2w 540)len 4 k ret C O X L Count K ltac:(lia)E)
as(x&y&Rx&Ry&Bound);rewrite A in Rx;rewrite B in Ry;congruence. }
destruct(Ybyd s t offs(n2w 540)len 4 3 ret C O X L Count ltac:(lia)ltac:(lia)E)as(last&Read&Range).
rewrite E3 in Read;injection Read as<-;split;[exact(Next 0 extra tx ltac:(lia)E0 E1)|];split;[exact(Next 1 tx wd ltac:(lia)E1 E2)|];split;[exact(Next 2 wd bal ltac:(lia)E2 E3)|lia].
Qed.
Definition Yc94:prog 64:=panLang.Call(Some(None,None))(strlit "ssz_check_offsets")
[Var Global(strlit "ssz_offs");panLang.Const(n2w 4);panLang.Const(n2w 540);loc "len"].
Lemma Yc95(scratch len:word 64)pc ls rt:
lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 4);ValWord(n2w 540);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets/\ls=(FEMPTY|+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 4)) |+ (strlit "fixed",ValWord(n2w 540)) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate].
Qed.
Theorem Yc96 {F}(s t:state 64 F)scratch len extra tx wd bal:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->
memory s(Ygp scratch(n2w 0)8)=panSem.Word extra ->memory s(Ygp scratch(n2w 1)8)=panSem.Word tx ->
memory s(Ygp scratch(n2w 2)8)=panSem.Word wd ->memory s(Ygp scratch(n2w 3)8)=panSem.Word bal ->
evaluate(Yc94,s)=(None,t) ->
w2n extra<=w2n tx/\w2n tx<=w2n wd/\w2n wd<=w2n bal/\w2n bal<=w2n len.
Proof.
intros C G L E0 E1 E2 E3 Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite L,G in Args;injection Args as<-.
rewrite C in Look;destruct(Yc95 _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yc93 en z scratch len extra tx wd bal rv C eq_refl eq_refl eq_refl eq_refl E0 E1 E2 E3 Body)end.
Qed.
End QaJ5.

Module QaJ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaD QaN Qgs QaK Qc5 QaG Qbf QaP QiG Qak QaGP QaGh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHa QaIO QW8 QaJ4 QaJ3 QaZ Qay Qb7 QaIQ QaGV Qhm Qa00 QaGS QaGN QaJ5 QaIU QJ Qaa.
Fixpoint store_payload_offsets off(keys:list string)(tail:prog 64):prog 64:=
match keys with[]=>tail|k::ks=>Seq(panLang.Store(scratch_field off)(loc k))(store_payload_offsets(off+8)ks tail)end.
Fixpoint scratch_values(mem:word 64->word_lab 64)(scratch:word 64)(off:N)(values:list(word 64)):Prop:=
match values with[]=>True|x::xs=>mem(scratch+n2w off)%w=panSem.Word x/\scratch_values mem scratch(off+8)xs end.
Lemma Yc97 {F} keys:forall off tail(s t:state 64 F)scratch(v:string->word 64)ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->Ya s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s/\globals u=globals s/\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off ->memory u a=memory s a) /\
(forall root start,reached root start(store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(YcO _ _ _ _ _ _ E)as(b&Put&Run).
destruct(YbH s b _(loc k)_(v k) (Yc6Y s scratch off G)(L k(or_introl eq_refl))Put)as(_&W&Other).
destruct(Ybj _ _ _ _ Put)as(Loc&Gl).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G)ltac:(intros key K;unfold Ya;rewrite Loc;apply L;right;exact K)ltac:(lia)Run)
as(u&Lu&Gu&Fields&Prev&Site&Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off)by(apply Yq;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by lia;exact W|exact Fields]|].
split;[intros a B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n)in Eq;lia|].
split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body].
Qed.
Definition Yc98:=["o_extra";"o_txs";"o_wd";"o_bal"].
Definition Yc99:=match YbyA with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition Yc9A:=match Yc99 with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Example installed_offset_writes:Yc99=store_payload_offsets 0 Yc98(Seq Yc94 Yc9A).
Proof. reflexivity. Qed.
End QaJ6.

Module QaJ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGY Qa00 QaIQ QaGV Qhm Qay Qam QaGS Qk7 QaGO.
Lemma Yc9B(scratch len:word 64)pc ls rt:
lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets/\ls=(FEMPTY|+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 3)) |+ (strlit "fixed",ValWord(n2w 44)) |+ (strlit "len",ValWord len)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Lemma Yc9C {F}(s t:state 64 F)scratch lo vh rq len:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "nlen")len ->
memory s(scratch+n2w 0)%w=panSem.Word lo ->memory s(scratch+n2w 8)%w=panSem.Word vh ->memory s(scratch+n2w 16)%w=panSem.Word rq ->
evaluate(Ybym,s)=(None,t) ->w2n lo<=w2n vh/\w2n vh<=w2n rq/\w2n rq<=w2n len.
Proof.
intros C G L E0 E1 E2 E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,G in Args;injection Args as<-.
rewrite C in Look;destruct(Yc9B _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Yc6I entry z scratch(n2w 44)len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(a&b&A&B&H).
pose proof(Yc6I entry z scratch(n2w 44)len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(c&d&C1&D&I).
destruct(Ybyd entry z scratch(n2w 44)len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(e&J&End).
change(memory s(scratch+n2w 0)%w=panSem.Word a)in A;change(memory s(scratch+n2w 8)%w=panSem.Word b)in B;
change(memory s(scratch+n2w 8)%w=panSem.Word c)in C1;change(memory s(scratch+n2w 16)%w=panSem.Word d)in D;change(memory s(scratch+n2w 16)%w=panSem.Word e)in J.
rewrite E0 in A;rewrite E1 in B,C1;rewrite E2 in D,J;injection A as<-;injection B as<-;injection C1 as<-;injection D as<-;injection J as<-;lia.
Qed.
End QaJ7.

Module QaJ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJ6 QaJ7 QaGY QaGX QaB QfI Qbg Qag Qab Qay.
Definition Yc9D:=["o_pl";"o_vh";"o_rq"].
Lemma Yc9E:Ybyj=store_payload_offsets 0 Yc9D(Seq Ybym YV8).
Proof. reflexivity. Qed.
Theorem Yc9F {F}(start s t:state 64 F)scratch lo vh rq len ret:
mapped start ->reached QG.entry_call start Ybyj s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->
evaluate(Ybyj,s)=(Some(panSem.Return ret),t) ->
exists b,reached QG.entry_call start YV8 b/\evaluate(YV8,b)=(Some(panSem.Return ret),t) /\
locals b=locals s/\globals b=globals s/\w2n lo<=w2n vh/\w2n vh<=w2n rq/\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite Yc9E in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl")then lo else if bool_decide(k="o_vh")then vh else rq).
assert(V:forall k,In k Yc9D ->Ya s(strlit k)(v k))by(intros k[<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(Yc97 Yc9D 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia)E)
as(c&Lc&Gc& (E0&E1&E2&_) &_&Path&Run).
destruct(YaD Ybym YV8 _ _ _ eq_refl Run)as(b&Check&Body).
pose proof(Path _ _ Site)as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc))as C.
assert(R:reached QG.entry_call start YV8 b)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc9C c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc)ltac:(unfold Ya;rewrite Lc;exact Len)E0 E1 E2 Check)as(A&B&D).
pose proof(Ydk _(YbQ 5)Ybym eq_refl c b _ C Check)as Clean.
assert(Lb:locals b=locals c)by(destruct(YbC _ _ _ _ _ Check Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End QaJ8.

Module QaJ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qdd QaN Qc5 Qbf QaP Qak QJ QQ Qae Qbg QfI QZd QX2 QWX Q0G QX1 QdY Qds QbL Qa0 Qhm Qip QaY Qa7 QXm QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa Qag QaGv QaGu QaGw QaN Qgs Qay QaZ QaD Qaw QaHA QaGb QaGc Qab QaB QfI QG6 Qae QaK Qad QcX QY QaGd QaGY QaGW Qaf QZ Qdh QaGO QW8 QbL QXm QaHB QjJ QjC Qak QoV QaG.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHD Qaj Qk2 Qsj QQb QaHC Qis QaHY QaHZ QaJ8 QaK Qae Qab.
Definition Yc9G input(start final:state 64 HostMemory)base scratch:=
let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in let np:=(base+n2w 18)%w in
exists b z n ret,reached QG.entry_call start Y3I b/\
evaluate(Y3I,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\
Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo b pl/\
w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yz/\
YaC1 b np input 18(w2n n).
Theorem Yc9H input(start final:state 64 HostMemory)base scratch:
mapped start ->Yc0x input start final base scratch ->YR7 input=62/\Yc9G input start final base scratch.

Proof.
intros M(en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(Yzu input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc0z input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)
as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc2q start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc)ltac:(unfold Yo in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)
as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc2s start alloc done1 scratch(base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yo in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)
as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaC1 b(base+n2w 18)%w input(Y3J input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc2t input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yo;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem Yc9I input(start final:state 64 HostMemory)base scratch:
mapped start ->Yc0x input start final base scratch ->YR7 input=62.
Proof. intros M View;exact(proj1(Yc9H input start final base scratch M View)). Qed.
Local Opaque guestAst evaluate_decls Yc0x.
Theorem Yc9J input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygn s ->evaluate(Ygn,s)=(None,t) ->
YR7 input=62.
Proof.
intros D At Run;destruct(Yc14 input ctxt s0 k s t D At Run)as(base&scratch&_&Bytes).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exact(Yc9I input(set_clock k s0)t base scratch M Bytes).
Qed.
End QaJ9.

Module QG1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QT0 Q5D Q6g Q8c Q38 Qab Q6h Qw5 Q8A Q8p Q8q Q6E QaO Qcb Qex QfE Qpc QYM QiG Q7l Qa1 Qa0 Q17 Qhu Q9m Q8G QFN Qan QqA Qgv QZ QU QbL.
Import asm.
Import Q9t Qxd QaD QS5 Q0F Q4v Q5E Qe5 QaGD Q9O QaGF QaGG Q0b QEH QNK Qtw QaB Qdd QaGH QdR QaGI QcX.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ QzE QfI Qbg QcD Qa6l Qa6o QlX.

Import Qhm QZ Qdd QdY QZd QX2 QX1 QWX Qds Q0G QaZ QaGN QW8 QiG Qgs QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QXm QaGe Qa01 Qa2Z QaGy QaGu QaGz QG6 QaH0 QaH2 QaH1 Qa39 QaH3 QaFB Qk2 Qgq Qmg Qo9 QaH4 QaH8 QaH9 QaH7 QaH5 QaH6 Qaj Qau Qzl Qsj QyL Qbl QFN Qfq QQb QaHD QjJ QGq QsO QaHF Qis.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers")
|_=>false end.
Example attempt_mark_body:attempt_mark(Yh guestFn_run_attempt)=true.
Proof. reflexivity. Qed.
Example attempt_excluded_callers:forallb(YaG attempt_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yc9K(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start Ygn d/\evaluate(Ygn,d)=(None,c) /\reached YnH c p u.
Lemma Yc9L a b:excludes_site attempt_mark outside_array_callers a=true ->
Yc9K b ->Yc9K(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9M k sh e b:attempt_mark(Dec k sh e b)=false ->Yc9K b ->Yc9K(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9N k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
Yc9K b ->Yc9K(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9O:Yc9K(Seq Ygn YnH).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers Ygn _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem Yc9P:Yc9K(Yh guestFn_main).
Proof. repeat first[exact Yc9O|apply Yc9L;[reflexivity|]|apply Yc9N;[reflexivity|]|apply Yc9M;[reflexivity|]]. Qed.
Import QaJ9 QjC.
Definition Yc9Q input:= (Y3J input=? 18) && (YR7 input=? 62) && (Yzu input<=? 134217712).
Theorem Yc9R input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_run_attempt)u ->Yc9Q input=true.
Proof.
intros D Path;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yc9P HostMemory _ start _ u _ M Site Tail attempt_mark_body)as(d&c&At&Run&Suffix).
unfold Yc9Q;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(Yc15 input ctxt s0 k d c D At Run)|exact(Yc9J input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(Yc16 input ctxt s0 k d c D At Run).
Qed.
Import Qqo.
End QG1.

Module QHq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD QJ Qvx Qgq Qa3d.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qei Qa3f Qzl Qa4v Qqo QG Qaj Q09 Qnh Qsj QsO QGq.
Definition Yc9S si ph eb:=Yalj(Yc2k+si+ph+eb).
End QHq.

Module QaJA.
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
Import QN QT QU Qx3 QA7 QbL Qe5 Qa0 QaG Qbc QzH QcK QdU QZ QaZ Qay Qa0W Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa7m QLN Qa0C QbW Qat QaE QbS QcV Qa1Z QpD Qc9 Qnn QGc QxH Qdl QdY QtG Qa0t QQ QoW Qmk Qa7n QtP QhL Qc7 QFu.
Local Opaque Yi.
Lemma Yc9T {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->
YbL s YbDY(1+(5+(1+((6+161)+4)))).
Proof.
intros M Len Small;apply(YsB s YbDZ(Seq YbDa YbDb)5 _).
- intros r t k;exact(@Ye6 F Yvz Yy5 YbDZ 5 eq_refl s r t k M).
- intros u E;assert(Mu:mapped u)by exact(YQ _ _ _ _ E M).
apply(YGU YbDa YbDb _ 4 u Mu);[|exact(@Ye6 F Yvz Yy5 YbDb 4 eq_refl)].
apply(YbDd u n Mu);[pose proof(YoX(strlit "ll")YbDZ 0 eq_refl s(n2w n)Len)as X;rewrite E in X;cbn[YuV]in X;rewrite(proj1 WORD_ADD_0)in X;exact X|exact Small].
Qed.
Definition Yc9U:=2+(113+(1+(5+(1+((6+161)+4))))).
Lemma Yc9V {F}:@Ycm F YI YbDX Yc9U.
Proof.
intros s r t k M;apply(YaPX s(strlit "ll")One(strlit "rlp_be_len") [Var Local(strlit "w")]YbDY 113 _ M).
intros vs pc ls sh Args Look entry;cbn[OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "w")))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look.
destruct(_&&_)%bool eqn:Accept in Look;[injection Look as<- L<-|discriminate Look].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Tail];subst.
destruct arg as[[w]| |];try discriminate Shape.
split;[intros o u j;exact(@length_price F entry o u j M)|intros ret u Run].
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDR entry u w ret V Run)as(len& -> &Small).
apply(Yc9T _ len);[exact(YQ _ entry _ _ Run M)| |exact Small].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yc9W:=1+(10+(1+(10+Yc9U))).
Theorem Yc9X {F}:@Ycm F YI Y2c Yc9W.
Proof.
intros s r t k M;apply(YGU(fst YbDW) (Seq(snd YbDW)YbDX)10 _ s M).
- intros o u j;exact(@Ye6 F Yvz Yy5(fst YbDW)10 eq_refl s o u j M).
- intros u o z j Mu;apply(YGU(snd YbDW)YbDX 10 _ u Mu);[|apply Yc9V].
intros res fin cost;exact(@Ye6 F Yvz Yy5(snd YbDW)10 eq_refl u res fin cost Mu).
Qed.
End QaJA.

Module QFi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu.
Definition YZ9(update digest:N)f:=
if bool_decide(f=strlit "rlp_encode_word")then Some Yc9W else Yamw update digest f.
Lemma Yc9Y {F} root(s:state 64 F)update digest:
Yb2 root s(Yh guestFn_mpt_set)update ->
Yb2 root s(Yh guestFn_mpt_root)digest ->YiY root s(YZ9 update digest).
Proof.
intros U R f ps p sh n D;unfold YZ9;destruct(bool_decide(f=strlit "rlp_encode_word"))eqn:K.
- apply bool_decide_spec in K;subst f;intros[= <-].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;apply Yfi,Yc9X.
- exact(Yan0 _ _ _ _ U R f ps p sh n D).
Qed.
Definition Yc9Z update digest:=7776239615+1944059872*(340+update)+digest.
Definition Yc9a update digest row:=normal_quote_using(Yamx row) (YZ9 update digest) (Yh guestFn_build_mpt_indexed).
Ltac reduce_sized_trie_calls update digest:=
change(YZ9 update digest(strlit "heap_mark"))with(Some 2);
change(YZ9 update digest(strlit "heap_release"))with(Some 5);
change(YZ9 update digest(strlit "rlp_encode_word"))with(Some 315);
change(YZ9 update digest(strlit "mpt_new"))with(Some 100);
change(YZ9 update digest(strlit "mpt_set"))with(Some update);
change(YZ9 update digest(strlit "mpt_root"))with(Some digest).
Lemma Yc9b update digest:YdJ(YZ9 update digest)Yin=Some(340+update).
Proof.
unfold Yin,Yamp,Yh,YdJ;cbn[guestFn_build_mpt_indexed body snd normal_quote_using].
reduce_sized_trie_calls update digest;cbn[YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;lia.
Qed.
Lemma Yc9c update digest:Yc9a update digest(340+update)=Some(Yc9Z update digest).
Proof.
unfold Yc9a,Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[Yamx YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
rewrite trie_window_checked;unfold Yc9Z;lia.
Qed.
End QFi.

Module QHr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi.
Lemma Yc9d {F} root(start:state 64 F)b:
Yb2 root start Yin b ->
reached_loops root start(Yamx b)(Yh guestFn_build_mpt_indexed).
Proof.
intro Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold Yamx in H;injection H as<-;exact(Yamt root start b Row).
Qed.
Local Opaque Yin YZ9 Yamx Yams guestFn_build_mpt_indexed.
Theorem Yc9e {F} root(start:state 64 F)update digest:
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(Yc9Z update digest).
Proof.
intros U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(Yamx(340+update))(YZ9 update digest)Env);
[apply Yc9d;exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(Yc9c update digest)].
Qed.
End QHr.

Module QIA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ Qt3 Qqb QbK Qob.
Lemma Yc9f {F} root(start:state 64 F)trie:
Yb2 root start(Yh guestFn_build_mpt_indexed)trie ->
Yb2 root start(Yh guestFn_payload_header) (YanB+2*trie).
Proof.
intro Indexed.
refine(YNN root start Yan8(Yan7 trie)_ _ _(YanE _) (YanC trie)).
intros f ps p sh n D;unfold Yan7;destruct(bool_decide(f=strlit "build_mpt_indexed"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;exact Indexed. }
intros Q;apply Yfi;exact(@YanD F f ps p sh n D Q).
Qed.
End QIA.

Module Q2m.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import QG1 QjJ QjC QcT QHq QGq Qis QyL Qa4v Qqo Qzl Qaj QFi QHr QIA.
Definition Yc9g update digest block:=
Yc9S Yamn(YanB+2*Yc9Z update digest)block.






Local Opaque YanB Yamy Yc9Z Yamn Yc2k.
End Q2m.

Module QaJB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna Qit QaG QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import Qow QaB QaHH QaK.
Definition Yc9h key(p:prog 64):=match p with
|Seq(Store _ _)(Seq(Store _ _)(Seq(Store a(panLang.Const _))_))=>
match Yyi key a with Some off=>off=?16|None=>false end|_=>false end.
Lemma Yc9i {F} key prog(s t:state 64 F)q:Yc9h key prog=true ->
Ya s key q ->mapped s ->evaluate(prog,s)=(None,t) ->w2n q<33806089704.
Proof.
destruct prog;try discriminate;destruct prog1;try discriminate;destruct prog2;try discriminate;
destruct prog2_1;try discriminate;destruct prog2_2;try discriminate;destruct prog2_2_1;try discriminate;
match goal with|-Yc9h _(Seq _(Seq _(Seq(Store ?a ?v)_)))=_ ->_=>destruct v;try discriminate;
cbn[Yc9h];destruct(Yyi key a)as[off|]eqn:Off;[|discriminate]end.
intros Eq Base M E;apply N.eqb_eq in Eq;subst off.
destruct(YpG _ _ _ _ E)as(u&S0&R0);destruct(YpG _ _ _ _ R0)as(v&S1&R1);
destruct(YpG _ _ _ _ R1)as(z&S2&R2).
assert(B:Ya v key q)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ S1)),(proj1(Ybj _ _ _ _ S0));exact Base).
lazymatch type of S2 with evaluate(Store ?a(panLang.Const ?c),v)=_=>pose proof(proj1(YbH v z a(panLang.Const c)_ c(Yae5 _ _ _ _ _ Off B)eq_refl S2))as Inside end.
assert(Mv:mapped v)by exact(YQ _ _ _ _ S1(YQ _ _ _ _ S0 M)).
rewrite(proj2 Mv)in Inside;destruct(YB5 _ Inside)as[Lo Hi].
change(2701131776<=w2n(q+n2w 16)%w)in Lo;change(w2n(q+n2w 16)%w+8<=33806089704)in Hi.
unfold word_add in Lo,Hi;rewrite !w2n_n2w in Lo,Hi;change(dimword 64)with 18446744073709551616 in*.
change(16 mod 18446744073709551616)with 16 in*;pose proof(w2n_lt q)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n q+16)18446744073709551616)as[Small|Big];[rewrite N.mod_small in Hi by lia;lia|].
replace(w2n q+16)with((w2n q+16-18446744073709551616)+1*18446744073709551616)in Lo by lia.
rewrite N.Div0.mod_add in Lo;rewrite N.mod_small in Lo by lia;lia.
Qed.
End QaJB.

Module QaJC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna Qit QaG QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import Qow QaB QaHH QaK QaJB QiZ.
Definition Yc9j:=4225761215.
Lemma Yc9k {F} allow key sh args q(s t:state 64 F):
@global_env F allow ->YaEq args=true ->Yc9h key q=true ->
globals_check allow q=true ->mapped s ->evaluate(DecCall key sh(strlit "scratch_alloc")args q,s)=(None,t) ->
YaEk(globals t)<Yc9j.
Proof.
intros Env Size Check Keep M E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&rt&v&z&u&Args&L&Alloc&Run& ->).
destruct(YaEu _ _ _ Size Args)as(bytes& -> &W);rewrite(proj1 M)in L.
destruct(Yd1 _ _ _ _ _ _ _ _ YzF L)as(w& [= <-] &Arg& ->).
destruct(YyT bytes(set_locals ls(dec_clock s))z v(proj1 M)Arg Alloc)as(p&low&P&Low&Above&_& -> &_&G).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ Alloc M).
assert(B:Ya entry key(Yp4 bytes p))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Yc9i key q entry u _ Check B Me Run)as Fits.
change(YaEk(globals u)<Yc9j);rewrite(globals_check_sound _ Env _ Keep _ _ _(proj1 Me)Run).
change(YaEk(globals z)<Yc9j).
unfold YaEk,Yc9j;rewrite G,!FLOOKUP_UPDATE.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change((match FLOOKUP(globals s)(strlit "frame_mem_ptr")with|Some(Val(Word f))=>if w2n f<=?w2n(Yp4 bytes p)then 1+(w2n(Yp4 bytes p)-w2n f)/8 else 2+dimword 64/8|_=>2+dimword 64/8 end)<4225761215). rewrite Low;cbn[ValWord].
destruct(N.leb_spec(w2n low)(w2n(Yp4 bytes p)));lia.
Qed.
End QaJC.

Module QaJD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna Qit QaG QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import Qow QaB QaHH QaK QaJB QiZ Qa0 QaJC Qi0 Qqg QQ.
Fixpoint capped_after_reset allow key(p:prog 64) :=match p with
|Seq a b=>QaP.framed key a&&capped_after_reset allow key b
|If _ a b=>capped_after_reset allow key a&&capped_after_reset allow key b
|Dec name _ _ b=>bool_decide(name<>key) &&capped_after_reset allow key b
|DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then
YaEq args&&Yc9h name b&&globals_check allow b
else bool_decide(name<>key) &&capped_after_reset allow key b
|_=>QaP.framed key p end.
Lemma Yc9l {F} allow key:@global_env F allow ->forall p,capped_after_reset allow key p=true ->
forall(s t:state 64 F),mapped s ->inactive key s ->evaluate(p,s)=(None,t) ->
inactive key t \/YaEk(globals t)<Yc9j.
Proof.
intros Env p;induction p;cbn[capped_after_reset];
try solve[intros C s t M I E;left;unfold inactive,Ya;rewrite(Ybk key _ C s t None E Logic.I);exact I].
- intros C st t M I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(YdU _ _ _ _ _ _ E)as(v&u&_&B& ->).
destruct(IHp C(set_var m v st)u M(YaEr _ _ _ st st D I)B)as[H|H];
[left;apply YaEs;assumption|right;exact H].
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya4 _ _ _ _ E)as(u&A&B).
refine(IHp2 Cb u t(YQ _ _ _ _ A M)_ B).
unfold inactive,Ya;rewrite(Ybk key _ Ca _ _ _ A Logic.I);exact I.
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IHp1 Ca st t M I E)|exact(IHp2 Cb st t M I E)].
- intros C st t M I E;destruct(bool_decide _)eqn:Alloc.
+apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[B G];apply Bool.andb_true_iff in B as[Size Check].
right;eapply Yc9k;eassumption.
+apply Bool.andb_true_iff in C as[D Tail];apply bool_decide_spec in D.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&u&z&Args&L&Run&B& ->).
lazymatch type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z(YQ _ _ _ _ Run M) (YaEr _ _ _ st u D I)B)as[H|H]end;
[left;apply YaEs;assumption|right;exact H].
Qed.
Example capped_erase_tail:capped_after_reset YaEz(strlit "go")YaI3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc9m {F}(s t:state 64 F):mapped s ->evaluate(Yi2,s)=(None,t) ->
inactive(strlit "go")t \/YaEk(globals t)<Yc9j.
Proof.
intros M E;rewrite erase_reset_site in E;destruct(Ya4 _ _ _ _ E)as(u&Reset&Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate Reset].
lazymatch type of Tail with evaluate(_,?st)=_=>refine(Yc9l _ _(@YaF1 F)_ capped_erase_tail st t M _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaJD.

Module QaJE.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

Import Qi0 Qh1 QQ QbW Qk9 QfG QnN.

Import Classical.
Import mlstring.
Import QaJD QaJC QlM QnF Qei Qli.
Definition Yc9n {F}(s:state 64 F):=N.min Yc9j(YaI5 s).
Lemma Yc9o {F}(s t:state 64 F)v r:mapped s ->eval s YeY=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(Yi2,dec_clock s)=(r,t) ->r<>Some TimeOut ->
match r with None|Some panSem.Continue=>Yc9n t<Yc9n s|_=>0<Yc9n s end.
Proof.
intros M G NZ P E Good;pose proof(YaI7 _ _ _ _ M G NZ P E Good)as Drop.
assert(L:0<Yc9j)by reflexivity.
destruct r as[exit|];[destruct exit|];unfold Yc9n;try lia.
- exfalso;exact(YEd Yi2 eq_refl _ _ E).
- destruct(Yc9m(dec_clock s)t M E)as[Stop|Bound];unfold YaI5 at 1;destruct(classical_dec _)as[Off|On];try contradiction;try lia.
unfold YaI5 at 1 in Drop;destruct(classical_dec _)as[Off|Ok];try contradiction;lia.
Qed.
Theorem Yc9p {F}:@Ycm F YI(While YeY Yi2)
(4+(4+Yme Yi2 YaE0)*Yc9j).
Proof.
intros s r t k M E NT W.
eapply N.le_trans with(m:=4+(4+Yme Yi2 YaE0)*Yc9n s).
- eapply(Ynt YI YeY Yi2(fun u j=>mapped u/\j=Yc9n u)_);
[|exact(conj M eq_refl)|exact E|exact NT|exact W].
intros u j v res z(Mu& ->)G NZ C Body Good;split;[intros i I;exact(Yb0Y(dec_clock u)_ _ _ Mu Body Good I)|].
pose proof(Yc9o u z v res Mu G NZ C Body Good)as R.
destruct res as[exit|];[destruct exit|];try exact R.
all:exists(Yc9n z);split;[exact R|split;[exact(YQ _ _ _ _ Body Mu)|reflexivity]].
- apply N.add_le_mono_l,N.mul_le_mono_l,N.le_min_l.
Qed.
End QaJE.

Module QaJF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY.
Import Parameters.
Import Qnj Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd Qi0 QaDg QaJE QaJC QhL QGz Qc9 Qc7 QIj.
Definition Yc9q:=4+(4+Yme Yi2 YaE0)*Yc9j.
Definition Yc9r:=4+(4+Yme YpY YaE1)*YbiF.
Definition Yc9s:=Eval vm_compute in(2+(2+(2+(1+(Yc9q+(1+(Yc9r+2))))))).


Local Opaque Yme.
End QaJF.

Module QaJG.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import Parameters.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QaK QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab.
Definition Yc9t:=fold_left YOW Yb0V(Yb0Q
|+ (strlit "_mpt_insert_node",YbvE) |+ (strlit "_mpt_delete_node_body",Yc9s)).
Definition Yc9u:=Eval vm_compute in match YaX Yc9t(strlit "mpt_set")with Some n=>n|None=>0 end.
End QaJG.

Module QaJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import Qa7q.
Definition Yc9v:list(exp 64):=[Var Local(strlit "top");Var Local(strlit "nd")].
Definition Yc9w:prog 64:=Call(Some(None,None))(strlit "_node_rlp_finish")Yc9v.
Definition Yc9x:=match Y68 with Seq _ p=>p|_=>Skip end.
Example pop_code:Y68=Seq Yc9w Yc9x.
Proof. reflexivity. Qed.
Lemma Yc9y:FLOOKUP Yi(strlit "_node_rlp_finish")=Some
([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh.
End QaJH.

Module QaJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW QaJH Qa7q.

Local Opaque evaluate.








Definition Yc9z:=1073392291.
End QaJI.

Module Qn0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import QG1 QjJ QjC QcT QHq QGq Qis QyL Qa4v Qqo Qzl Qaj QFi QHr QIA QN Q2m Qa83 Qa7R QaJG QaDg QIj Qli QaJH Qa7q QaF9 QbW QbS Qvl QbK Qh1 QnC Qk9 Qnj Qat QAQ QkJ Qa6S QcV Qj9 QlY Qei QaJI.
Import finite_map.
Import string.
Import mlstring.
Definition YcA0:=Yb0R Yb0Q(Ybqd Ykp YaE2 Yc9z)guestFn__node_rlp_fill.
Definition YcA1:=Eval vm_compute in match YcA0 with Some n=>n|None=>0 end.


Definition YcA2:=fold_left YOW Yb0V(Yb0Q|+ (strlit "_node_rlp_fill",YcA1)).
Definition Y8A:=Eval vm_compute in match YaX YcA2(strlit "mpt_root")with Some n=>n|None=>0 end.
Lemma YcA3:YaX YcA2(strlit "mpt_root")=Some Y8A.
Proof. vm_compute;reflexivity. Qed.


Local Opaque Yb0Q Yme Yi panSem.evaluate.




Local Transparent Yi panSem.evaluate.
End Qn0.

Module QaJJ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e Qa6g Qa6U QB7 Qav QSH.
Lemma YcA4 {F} (s:state 64 F)a b qb x y tmp:
full_workspace s a b qb x y tmp ->full_workspace(dec_clock s)a b qb x y tmp.
Proof. destruct 1;constructor;assumption. Qed.
Lemma YcA5 {F} (s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(YMk,s)=(r,t) ->r<>Some TimeOut ->source_work YI YMk s=Some k ->k<=YazK.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPP st/\n=1+YVW st).
assert(B:k<=YI YMk+(YI YMk+pass_cost)*(1+YVW s)).
{ eapply(Ynt YI YazJ YD6 inv pass_cost);[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcA4 _ _ _ _ _ _ _ Init)as At.
assert(A:YbOx(dec_clock st))by(apply YbPQ;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YbPO(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb02 _ _ _ Run)].
exists(1+YVW u);split.
- pose proof(YbPN(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YVW(dec_clock st)=YVW st).
{ unfold YVW;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiO;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YQ _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPS(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YazK;pose proof(YazL s);nia.
Qed.
Local Opaque YMk Yb3g source_work evaluate YaX YCP.
Lemma YcA6 {F} (s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(Yb3f,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb3f s=Some k ->
k<=1+YazK+Yb3k.
Proof.
intros M I E NT W;rewrite Yb3h in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(YMk,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaN YI YMk s)as(j&J).
pose proof(YcA5 _ _ _ _ M I Loop NT J);rewrite<-!Ybb,J in W;injection W as<-;change(1+j<=1+YazK+Yb3k);lia.
- destruct(YaN YI YMk s)as(j&J).
pose proof(YcA5 _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaN YI Yb3g mid)as(h&H).
pose proof(@YaIb F _ 2 YaX6 _ _(f_equal snd init_finish_prices)mid r t h
(YQ _ _ _ _ Loop M)E NT H).
rewrite<-!Ybb,J,H in W;injection W as<-;change(1+(j+h)<=1+YazK+Yb3k);lia.
Qed.
Import QSH.
Definition YcA7 {F} (s:state 64 F):=forall u,caller_path Yb3e Yb3f u Qa6D.inverse_body s ->YbPP u.
Theorem YcA8 {F} (s t:state 64 F)r k:
mapped s ->YcA7 s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k<=Yazw.
Proof.
intros M Init E NT W;pose proof(Yb3d _ _ _ _ Yb3j(1+YazK+Yb3k)s r t k Yb3i
(@Ye6 F _ YaX6 _ _(f_equal fst init_finish_prices))ltac:(lia)
(fun u P Mu r' t' j=>YcA6 u t' r' j Mu(Init u P))M E NT W)as Bound.
assert(Num:Yb3j+(1+YazK+Yb3k)=Yazw+1)by(vm_compute;reflexivity);lia.
Qed.
Theorem YcA9 {F} (s:state 64 F)hp:mapped s ->Yb2u hp ->Yb2y s hp ->
YbPP s.
Proof.
intros Map Space Layout;exists(Y0z hp 0),(Y0z hp 1),(Y0z hp 4),(Y0z hp 2),(Y0z hp 3),(Y0z hp 5).
constructor;try assumption.
all:try solve[exact(Layout _ 0%nat eq_refl)|exact(Layout _ 1%nat eq_refl)|exact(Layout _ 2%nat eq_refl)|exact(Layout _ 3%nat eq_refl)|exact(Layout _ 4%nat eq_refl)|exact(Layout _ 5%nat eq_refl)].
all:try solve[apply Yb2r;[exact Map|apply Yb2v;[exact Space|lia]]].
all:try solve[exact(proj2(proj2(Yb2v hp 4 Space ltac:(lia))))].
all:unfold Yb3V;repeat first[split|solve[apply Yb3c;[exact Space|lia]]|solve[apply N.lt_le_incl,Yb3c;[exact Space|lia]]|solve[apply Yb3b;[exact Space|lia|lia|lia]]].
Qed.
End QaJJ.

Module QaJK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e QB7 Qav QSH Qaw Qae Qa6g Qa6U Qab Qdy.
Definition YcAA(hp:word 64):=Yab hp(n2w 416).
Definition YcAB(hp:word 64)(i:nat):=Nat.iter i YcAA hp.
Fixpoint raw_bind hp i names(ls:fmap decname(v 64)):=match names with
|[]=>ls|key::rest=>raw_bind hp(S i)rest(ls|+ (key,ValWord(YcAB hp i)))end.
Lemma YcAC {F} (s t:state 64 F)pc ls sh v:
mapped s ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\v=ValWord hp/\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(YcAA hp)) /\w2n(YcAA hp)<=w2n Yz.
Proof.
intros M L E;unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdT entry t(n2w 416)v(proj1 M)eq_refl E)as(p&P&_&Room& -> &_&Global).
exists p;split;[exact P|split;[reflexivity|split;[rewrite Global,FLOOKUP_UPDATE;reflexivity|exact Room]]].
Qed.
Local Opaque Yb3f Yi evaluate.
Lemma YcAD {F} hp names i(s u:state 64 F)tail:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(YcAB hp i)) ->
caller_path Yb3e Yb3f u(Yb2w names tail)s ->
exists st,mapped st/\locals st=raw_bind hp i names(locals s) /\
(names<>[] ->w2n(YcAB hp(i+List.length names)%nat)<=w2n Yz) /\
caller_path Yb3e Yb3f u tail st.
Proof.
revert i s;induction names as[|key rest IH];intros i s M Ptr P.
- exists s;split;[exact M|split;[reflexivity|split;[congruence|exact P]]].
- cbn[Yb2w]in P;rewrite Yb3h in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Look&_)end;injection Args as<-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>
destruct(YcAC s _ _ _ _ _ M Look H)as(p&Key& -> &Updated&Room);
pose proof(YQ _ _ _ _ H(M:mapped(set_locals _(dec_clock s))))as Map end.
rewrite Ptr in Key;injection Key as<-.
match goal with T:caller_path _ _ _(Yb2w rest tail) ?st|-_=>
rewrite<-Yb3h in T;destruct(IH(S i)st Map Updated T)as(z&Mz&Loc&Limit&End)end.
exists z;split;[exact Mz|split;[exact Loc|split;[|exact End]]].
intros _;cbn[List.length];rewrite Nat.add_succ_r,<-Nat.add_succ_l.
destruct rest;[cbn[List.length];rewrite Nat.add_0_r;exact Room|apply Limit;discriminate].
Qed.
End QaJK.

Module QaJL.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e QB7 Qav QSH Qaw Qae Qa6g Qa6U Qab Qdy QaJK.
Lemma YcAE {F} key keys body(s u:state 64 F):mapped s ->
caller_path Yb3e Yb3f u(Yb2w(key::keys)body)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn[Yb2w]in P;rewrite Yb3h in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Look&_)end;injection Args as<-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(YcAC s _ _ _ _ _ M Look H)as(p&Ptr&_);eauto end.
Qed.
Theorem YcAF {F} (s u:state 64 F):mapped s ->
caller_path Yb3e Yb3f u Qa6D.inverse_body s ->
exists hp st ls,mapped st/\locals st=raw_bind hp 0 YPZ ls/\
w2n(YcAB hp 6)<=w2n Yz/\caller_path Yb3e Yb3f u Yb2x st.
Proof.
intros M P;change Qa6D.inverse_body with(Yh guestFn_fq12_inv)in P;rewrite checked_allocation_prefix,Yb3h in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st)in T;rewrite<-Yb3h in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(YQ _ ent _ _ H(M:mapped ent))end. }
destruct(YcAE(strlit "r0") (List.tl YPZ)Yb2x entry u Map Tail)as(hp&Ptr).
destruct(YcAD hp YPZ 0 entry u Yb2x Map Ptr Tail)as(st&Ms&Loc&Bound&Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End QaJL.

Module QaJM.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e Qa6g Qa6U QB7 Qav QSH.
Import Parameters SourceSemantics.

Import alignment.
Import Qit QaA4 Qa6V Qvk QaK QaJJ QtD QaJL QaJK Qae QZ.
Lemma YcAG p:aligned 3(YcAA p)=true.
Proof. apply aligned_align. Qed.
Lemma YcAH hp i:ordinaryDomain hp ->(i<=6)%nat ->
w2n(YcAB hp i)=w2n hp+416*N.of_nat i.
Proof.
intros Dom;induction i as[|i IH];intro Cap;[change(w2n hp=w2n hp+0);lia|].
rewrite Nat2N.inj_succ;change(YcAB hp(S i))with(YcAA(YcAB hp i)).
pose proof(YB5 hp Dom)as Bounds;change heapEnd with 33806089704 in Bounds.
assert(Prev:=IH ltac:(lia)).
assert(Al:aligned 3(YcAB hp i)=true)by(destruct i;[exact(YLF hp Dom)|apply YcAG]).
apply aligned_iff in Al;change(w2n(YcAB hp i)mod 8=0)in Al.
unfold YcAA,Yab;rewrite w2n_align;change(w2n(YcAB hp i+n2w 423)%w/8*8=w2n hp+416*N.succ(N.of_nat i)).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YcAI hp i:ordinaryDomain hp ->(i<=6)%nat ->YcAB hp i=Y0z hp(N.of_nat i).
Proof.
intros D Bound;pose proof(YB5 hp D)as Room;change heapEnd with 33806089704 in Room.
rewrite<-(n2w_w2n(YcAB hp i)),<-(n2w_w2n(Y0z hp(N.of_nat i))).
rewrite(YcAH hp i D Bound),Yb2t by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Lemma YcAJ {F} (s:state 64 F)hp ls:ordinaryDomain hp ->
locals s=raw_bind hp 0 YPZ ls ->Yb2y s hp.
Proof.
intros Dom L name idx Nth;unfold Ya;rewrite L.
do 6(destruct idx as[|idx];[injection Nth as<-;cbn[YPZ List.map raw_bind];rewrite !FLOOKUP_UPDATE;rewrite<-YcAI by(exact Dom||lia);reflexivity|]).
destruct idx;discriminate Nth.
Qed.
Theorem YcAK {F} (s t:state 64 F)r k:
mapped s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k<=Qa6D.Yazw.
Proof.
intros M E NT W;apply(YcA8 s t r k M);try assumption.
intros u Path;destruct(YcAF s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YPZ List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPV st u hp Map Ptr Init)as Dom.
assert(Space:Yb2u hp).
{ split;[exact(proj1(YB5 _ Dom))|split;[rewrite(YcAH hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YLF hp Dom)]]. }
refine(YcA9 u hp _ Space(Yb3m st u hp(YcAJ st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YR6 _ _ _ _ _ Init _ _(reached_root Yb2x st))).
Qed.
End QaJM.

Module QHw.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qqt Qc2 QbK QkJ QbS QAQ Qa6g Qa6D QB7 Qav QU QbW.
Import alignment.
Import Quc QaJJ QaJM.
Lemma YcAL {F} root(start:state 64 F):Yb2 root start(Yh guestFn_frame_start)YbqV.
Proof.
refine(Yapg _ _ _ _(Yare root start _)startup_budget_checked).
intros s r t k Site M E NT W.
eapply N.le_trans;[exact(YcAK s t r k M E NT W)|].
vm_compute;discriminate.
Qed.
Local Opaque Yauy YbqV YbqW Yi Yh.
Theorem YcAM {F} root(start:state 64 F)driver price:
YaX(YbqZ driver)(strlit "process_message_call")=Some price ->
Yb2 root start(Yh guestFn_run_frames)driver ->
Yb2 root start(Yh guestFn_process_message_call)price.
Proof.
intros Priced Driver.
assert(Base:YiY root start(YaX Yauy)).
{ intros f ps p sh n D Q;apply Yfi;exact(Yauz _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:Yb2 root start(Yh guestFn_frame_open)5856480364847).
{ apply Yfi;exact(Yagx _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dr:FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)))by(vm_compute;reflexivity).
pose proof(Y70 root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y70 root start _ _ _ _ _ _ B St(YcAL root start))as C.
pose proof(Y70 root start _ _ _ _ _ _ C Dr Driver)as Seed.
assert(Table:YiY root start(YaX(YbqZ driver))).
{ unfold YbqZ;exact(Yoz YOW(fun m=>YiY root start(YaX m)) (YarU root start)YbqY(YbqX driver)Seed). }
assert(Wrapper:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
exact(Table _ _ _ _ _ Wrapper Priced).
Qed.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Quc QaX Qbe QsB QQB QbW QbK QAQ QbS Qat Qc2 QGA QBB QiN QaF8 Qa50 Qvv.
Local Opaque Yauy YbqV Yi Yh YasE Yaa7.
Theorem YcAN {F} root(start:state 64 F)decoder price:
Ybqm decoder=Some price ->
Yb2 root start(Yh guestFn_htab_truncate)(8+Yaa7(2^64)) ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)decoder ->
Yb2 root start YV price.
Proof.
intros Checked Roll Decode.
assert(Base:YiY root start(YaX Yauy)).
{ intros f ps p sh n D Q;apply Yfi;exact(Yauz _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:Yb2 root start(Yh guestFn_frame_open)5856480364847).
{ apply Yfi;exact(Yagx _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dec:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
assert(Tr:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
pose proof(Y70 root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y70 root start _ _ _ _ _ _ B St(YcAL root start))as C.
pose proof(Y70 root start _ _ _ _ _ _ C Dec Decode)as D.
pose proof(Y70 root start _ _ _ _ _ _ D Tr Roll)as Seed.
assert(Table:YiY root start(YaX(Ybql decoder))).
{ unfold Ybql;exact(Yoz YOW(fun m=>YiY root start(YaX m)) (YarU root start)Ybqb(Ybqk decoder)Seed). }
exact(YNN root start _ _ Table _ _(YSR _)Checked).
Qed.

Lemma YcAO {F} root(start:state 64 F):
Yb2 root start(Yh guestFn_htab_truncate)(8+Yaa7(2^64)) ->
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->
Yb2 root start YV Ybqn.
Proof.
intros Roll Layout;apply(YcAN root start _ _ ordered_row_checked Roll).
intros s r t k Site M;exact(YafC s M(Layout s Site M)r t k).
Qed.
End QHw.

Module QaJN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QU QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q Qn0 QaJG QaDg QIj Q2m QHq QFi QHr.




Definition YcAP:=Ybrm Yc9u Y8A YasH.
Definition YcAQ:=Eval vm_compute in match YcAP with Some n=>n|None=>0 end.












Local Opaque YbqO Ybsa YcAQ Ybsb Ybrm Y6p YbqR YbsY.
End QaJN.

Module Q19.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import QG1 QjJ QjC QcT QHq QGq Qis QyL Qa4v Qqo Qzl Qaj QFi QHr QIA QN Q2m Qa83 Qa7R QaJG QaDg QIj Qli QaJH Qa7q QaF9 QbW QbS Qvl QbK Qh1 QnC Qk9 Qnj Qat QAQ QkJ Qa6S QcV Qj9 QlY Qei QaJI.
Import finite_map.
Import string.
Import mlstring.
Import QaJN Qn0.

Local Opaque Yb0Q Yme Yi panSem.evaluate.




Local Transparent Yi panSem.evaluate.
End Q19.

Module Qqf.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q QaJG QaDg QIj Q2m QHq QFi QHr QHw QaJN Qn0 Q19 Qaj QG1 QjJ QjC Qat QU Qaa Qi0 QzN QDg Qbi QbW Qa4y Qau.
Definition window_rows processing:=(row_fixed+processing)*(1+Yahj).
Lemma YcAR {F} root(start:state 64 F)processing:
Yb2 root start Yal processing ->Yb2 root start Yek(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(QmV.priced_row root start processing P)as Price.
set(b:=26+Yalv+processing)in*.
assert(B:k<=4+(4+b)*(1+Yahh s)).
{ eapply(Ynt YI tx_guard Ydv
(fun st j=>mapped st/\reached root start Yek st/\j=1+Yahh st)b);
[|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map&Visit& ->)G Nz Tick Step NT.
assert(Row:reached root start Ydv(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEd Ydv eq_refl _ _ Step).
- exists(1+Yahh u);split;[pose proof(Yahi st u(proj2 Map)Step);lia|].
split;[exact(YQ _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold window_rows;change(row_fixed+processing)with(4+b) ||replace(row_fixed+processing)with(4+b)by(unfold b,row_fixed;lia).
pose proof(Yahk s);nia.
Qed.
Definition YcAS update digest processing(other:mlstring->N)f:=
if bool_decide(f=YanJ)then window_rows processing else if bool_decide(f=strlit "build_mpt_indexed")
then Yc9Z update digest else other f.










Local Opaque YbqO Ybsa YcAQ Ybsb Ybrm Y6p YbqR YbsY.
End Qqf.

Module QaJO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Definition YcAT {F} (s:state 64 F):N:=1+match eval s(Yez 24)with
|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma YcAU {F} (s:state 64 F):YcAT s<=2^64.
Proof.
unfold YcAT;destruct(eval s(Yez 24))as[[[w]| | ]|];try lia;pose proof(w2n_lt w);change(w2n w<2^64)in H;lia.
Qed.
Lemma YcAV {F} (s:state 64 F)v:eval s YMS=Some(ValWord v) ->v<>n2w 0 ->
exists tab saved current,Ya s(strlit "t")tab/\Ya s(strlit "n")saved/\
memaddrs s(tab+n2w 24)%w/\Yj s tab 24=Word current/\w2n saved<w2n current.
Proof.
intros G NZ;unfold YMS in G;cbn[eval]in G.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[saved]| | ]|]eqn:N;try discriminate G.
destruct(eval s(Yez 24))as[[[current]| | ]|]eqn:C;try discriminate G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved)(w2n current));[|injection G as<-;contradiction].
unfold Yez in C;cbn[eval]in C.
destruct(FLOOKUP(locals s)(strlit "t"))as[[[tab]| | ]|]eqn:T.
all:try solve[unfold increment in C;cbn[eval extra.OPT_MMAP]in C;rewrite T in C;discriminate C].
rewrite(Ybd s _ tab _ T)in C;cbn[mem_load mem_load_f ValWord is_wf_shape]in C.
destruct(classical_dec _)as[D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w)eqn:Cell;injection C as<-.
exists tab,saved,w;repeat split;assumption.
Qed.
End QaJO.

Module QaJP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QQB QaJO QJ.
Definition YcAW(_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End QaJP.

Module Qyg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaN.
Lemma binding_return_frame {F} k sh f args q root(start s t:state 64 F)ret:
reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcQ s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root(start s t:state 64 F)ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=YcQ s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End Qyg.

Module QaJQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qyg QJ QaN.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition YcAX(p:prog 64):=forall(s t:state 64 F)tab,reached root start p s ->code s=Yi ->
Ya s(strlit "t")tab ->evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u z,reached root start YaXz u/\Ya u(strlit "t")tab/\ Yl u=Yl s/\
evaluate(YaXz,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ Yl z=Yl t.
Lemma YcAY k sh e q:k<>strlit "t" ->YcAX q ->YcAX(Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&_&_&R&Run& ->).
apply(P(set_var k v s)last tab R C);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Run].
Qed.
Lemma YcAZ k sh f es q args pc rt:k<>strlit "t" ->FLOOKUP Yi f=Some(args,(pc,rt)) ->
@YaXj F pc ->YcAX q ->YcAX(DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E)as(vs&b&ls&shape&v&u&z&_&L&_&B&R&Run& ->).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Te:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(P entry z tab R(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Te Run)as(v0&z0&Next&T0&Fr&R0&End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact(eq_trans Fr(Pure st u _ C B))end|auto]].
Qed.
Lemma YcAa g q:YcAX q ->YcAX
(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|]eqn:G;try discriminate E;destruct(negb _)eqn:Take in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn[evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YcAb:YcAX(Yh guestFn_htab_del).
Proof.
apply YcAY;[discriminate|apply YcAY;[discriminate|]].
eapply YcAZ;[discriminate| |exact YyK|];[vm_compute;reflexivity|].
apply YcAa,YcAY;[discriminate|].
eapply YcAZ;[discriminate| |exact Y0J|];[vm_compute;reflexivity|].
apply YcAa,YcAY;[discriminate|apply YcAY;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End QaJQ.

Module QaJR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF QaJQ Qyg QJ.
Theorem YcAc {F} root(initial s t:state 64 F)tab current:
reached root initial(Yh guestFn_htab_del)s ->code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 24)%w ->
Yj s tab 24=panSem.Word current ->0<w2n current ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(after last:state 64 F)next,reached root initial YaY0 after/\Yj after tab 24=panSem.Word next/\ w2n next+1=w2n current/\
Ya after(strlit "t")tab/\ evaluate(YaY0,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct(YcAb root initial _ _ _ Site C T E)as(u&z&Cu&Tu&Fu&Hit&Fz).
assert(Mu:memory u=memory s)by exact(YaY3 _ _ Fu).
assert(Du:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fu).
assert(Read:eval u(Yez 24)=Some(ValWord current)).
{ apply(YaXh u tab current Tu);[rewrite Du;exact Dom|unfold Yj;rewrite Mu;exact Old]. }
rewrite YaY2 in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit)as(next&z' &V&_&Stage&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in Rest end.
assert(Keys:Ya start(strlit "count") (current-n2w 1)%w/\ Ya start(strlit "t")tab).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y2B,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(Yio Y2B eq_refl _ _ _ Sh)). }
assert(Kx:Ya x(strlit "count") (current-n2w 1)%w/\ Ya x(strlit "t")tab).
{ split;unfold Ya;[rewrite(Ybk(strlit "count")Y2B eq_refl _ _ _ Sh Logic.I);exact(proj1 Keys)|
rewrite(Ybk(strlit "t")Y2B eq_refl _ _ _ Sh Logic.I);exact(proj2 Keys)]. }
destruct(YcO _ _ _ _ _ _ Rest)as(y&Put&Run).
destruct(YbH x y _(Var Local(strlit "count"))_ _(Ybd x _ _(n2w 24) (proj2 Kx)) (proj1 Kx)Put)as(_&Stored&_).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia.
- split;[unfold Ya;rewrite(proj1(QaK.Ybj _ _ _ _ Put));exact(proj2 Kx)|split;[exact Run|exact(YaY3 _ _ Fz)]].
Qed.
End QaJR.

Module QaJS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Definition YcAd {F}(s:state 64 F)tab:=w2n(theWord(Yj s tab 24)).
End QaJS.

Module QaJT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QcX Qoj Qfo Qk7 QaAz Qmd QbL QaP QaDM Qbv Qa8w Qa8L Qip.
Lemma YcAe {F}(s t:state 64 F)tab rv:Ya s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(kb&z1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(nodes&z2&_&R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(n&last&Read&Body& ->).
lazymatch type of Read with eval ?st _=_=>set(entry:=st)in*end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
destruct(Yg0 _ _ _ Read)as(w& ->).
pose proof(YbF2 entry(strlit "t")tab 56(n2w 0)w T Empty Read)as ->.
lazymatch type of Body with evaluate(Seq(While ?g ?p) ?ret,?st)=_=>set(cur:=st)in*;
assert(Guard:eval cur g=Some(ValWord(n2w 0)))by reflexivity;
assert(Loop:evaluate(While g p,cur)=(None,cur))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,Loop in Body;
assert(Nn:Ya cur(strlit "n")(n2w 0))by reflexivity end.
destruct(YlZ cur last(Var Local(strlit "n")) (n2w 0)rv Nn Body)as[->_];reflexivity.
Qed.

Import alist.
Lemma YcAf {F}(s t:state 64 F)tab rv:code s=Yi ->Ya s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros C Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(klen&z1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&z2&_&R2& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&pc&ls&rt&val&z&last&Args&L&Search&Tail& ->).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)_=_=>set(entry:=st)in*end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;destruct(FLOOKUP(locals entry)(strlit "key"))as[key|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Search with evaluate(_,?st)=_=>set(callee:=st)in Search end.
assert(Tc:Ya callee(strlit "t")tab)by(unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YcAe _ _ _ _ Tc Empty Search)as ->.
lazymatch type of Tail with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(mid:=st)in*;
destruct(Y5f mid last g p q rv eq_refl Tail)as(w&G&End);
assert(One:eval mid g=Some(ValWord(n2w 1)))by reflexivity;rewrite One in G;injection G as<- end.
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return rv),last))in End.
exact(proj1(YlZ mid last(panLang.Const(n2w 0)) (n2w 0)rv eq_refl End)).
Qed.
End QaJT.

Module QaJU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import byte.
Fixpoint misses_store_words(slot addr:word 64)(xs:list(word_lab 64)):bool:=
match xs with[]=>true|_::tl=>bool_decide(slot<>addr) &&misses_store_words slot(addr+bytes_in_word)%w tl end.


Definition store_misses {F} (s:state 64 F)slot a e:=forall addr v,
eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr(flatten v)=true.
End QaJU.

Module QaJV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJU.
Fixpoint store_block(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>store_block a&&store_block b
|Dec _ _ _ b=>store_block b
|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true
|_=>false end.
End QaJV.

Module QaJW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJU QaJV QaJS.
Import byte.
Fixpoint bounded_store_words(slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=
match xs with[]=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&
bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End QaJW.

Module QaJX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QaJS QaAz QaJW QaJU.
Theorem YcAg {F} (s t:state 64 F)tab leaf slot test value:
Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->
eval s YaY5=Some(ValWord slot) ->slot=(tab+n2w 24)%w ->
eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->
evaluate(YaY0,s)=(Some(panSem.Return value),t) ->
Yj t tab 56=Word(n2w 0).
Proof.
intros T L A D G Yes E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return value),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(Yio(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybj _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Au:eval u YaY5=Some(ValWord slot))by(unfold YaY5 in*;change(eval u(Op Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn[eval extra.OPT_MMAP]in*;rewrite Lu;exact A).
unfold Yj;rewrite(YaY8 _ _ _ _ _ _ Tu Le Au E)by(subst slot;frame_offsets).
destruct(YbH _ _ _ _ _ _(Ybd s _ _(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=_)Put)as(_&Cell&_);exact Cell.
Qed.

Theorem YcAh {F}(s t:state 64 F)tab test ret:Ya s(strlit "t")tab ->eval s YaY4=Some(ValWord test) ->
test<>n2w 0 ->evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->
Yj t tab 24=Yj s tab 24 \/Yj t tab 56=Word(n2w 0).
Proof.
intros T G Nz Run;destruct(YbXD s t ret Run)as(nodes&leaf&_&Nodes&Leaf&_).
assert(D:negb(bool_decide(test=n2w 0))=true)by(destruct(bool_decide(test=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
pose proof(YB4 s _ nodes leaf(n2w 0)Nodes Leaf)as Slot.
change(eval s YaY5=Some(ValWord(YbO nodes leaf(n2w 0))))in Slot.
destruct(classical_dec((tab+n2w 24)%w=YbO nodes leaf(n2w 0)))as[Hit|Miss].
- right;eapply YcAg;[exact T|exact Leaf|exact Slot|symmetry;exact Hit|exact G|exact D|exact Run].
- left;eapply YaY9;eassumption.
Qed.
End QaJX.

Module QaJY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QaJS QaJT QaJW QaJX QaAz.
Definition YcAi {F}(s:state 64 F):=exists tab,Ya s(strlit "t")tab/\Yj s tab 56=Word(n2w 0).
Definition YcAj {F}(s:state 64 F):N:=if classical_dec(YcAi s)then 1 else YcAT s.
Definition YcAk {F} root(start:state 64 F):=forall s after z tab next,
reached root start YSx s ->mapped s ->Yao YMS s=true ->
reached truncate_body(dec_clock s)YaY0 after ->Ya after(strlit "t")tab ->
Yj after tab 24=Word next ->eval after YaY4=Some(ValWord(n2w 0)) ->
evaluate(YaY0,after)=(Some(panSem.Return(ValWord(n2w 1))),z) ->
YcAd z tab<=w2n next \/Yj z tab 56=Word(n2w 0).
Theorem YcAl {F} root(start:state 64 F):YcAk root start ->forall s u r finish,
reached root start YSx s ->mapped s ->Yao YMS s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YSx,s)=(r,finish) ->r<>Some TimeOut ->YcAj u<YcAj s.
Proof.
intros Protect s u r finish Site M On Body Loop Done.
pose proof On as Cond;unfold Yao in Cond;destruct(eval s YMS)as[[[v]| | ]|]eqn:G;try discriminate Cond.
apply Bool.andb_true_iff in Cond as[NZ Tick];apply Bool.negb_true_iff in Tick;apply N.eqb_neq in Tick.
assert(Pos:v<>n2w 0)by(intro E;subst;discriminate NZ).
destruct(YcAV s v G Pos)as(tab&saved&current&T&N&Dom&Cell&Above).

destruct(Yb6d truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Ybv3 YMS truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&L&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@memaddrs 64 F)Fr)as De;change(memaddrs entry=memaddrs s)in De.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
assert(Nonempty:~YcAi s).
{ intros(tab' &T' &Zero);unfold Ya in T';rewrite T in T';injection T' as<-.
pose proof(YcAf entry last tab _(eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite Me;exact Zero)Del)as Bad;discriminate Bad. }
unfold YcAj;destruct(classical_dec(YcAi s));[contradiction|].
destruct(classical_dec(YcAi u))as[Empty|Live].
{ unfold YcAT;rewrite(YaXh s tab current T Dom Cell);cbn[ValWord];lia. }
destruct(YcAc truncate_body(dec_clock s)entry last tab current RS(eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite De;exact Dom)ltac:(unfold Yj;rewrite Me;exact Cell)ltac:(lia)Del)
as(after&z&next&Reach&Stored&Paid&Ta&Tail&Mem).
pose proof(f_equal(@memory 64 F)End)as EndMem;change(memory u=memory last)in EndMem.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Loc;exact T).
assert(NotZero:Yj z tab 56<>Word(n2w 0)).
{ intro H;apply Live;exists tab;split;[exact Tu|unfold Yj in*;rewrite EndMem,<-Mem;exact H]. }
destruct(YbXD after z _ Tail)as(nodes&leaf&test&_&_&RootTest).
assert(Bound:YcAd z tab<=w2n next).
{ destruct(classical_dec(test=n2w 0))as[->|Different].
- destruct(Protect s after z tab next Site M On Reach Ta Stored RootTest Tail);tauto.
- destruct(YcAh after z tab test _ Ta RootTest Different Tail)as[Same|Zero];[unfold YcAd;rewrite Same,Stored;reflexivity|contradiction]. }
destruct(Yj z tab 24)as[actual]eqn:Final;unfold YcAd in Bound;rewrite Final in Bound;cbn[theWord]in Bound.
assert(U:Yj u tab 24=Word actual)by(unfold Yj in*;rewrite EndMem,<-Mem;exact Final).
assert(Du:memaddrs u(tab+n2w 24)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom).
unfold YcAT;rewrite(YaXh u tab actual Tu Du U),(YaXh s tab current T Dom Cell);cbn[ValWord];lia.
Qed.
Theorem YcAm {F} root(start:state 64 F):YcAk root start ->
Yb2 root start YSx(Yaa7(2^64)).
Proof.
intros Repairs s r t k Site M Run Done Work.
assert(B:k<=7+(7+5268402250320)*YcAj s).
{ eapply(Ynt YI YMS truncate_body
(fun st j=>reached root start YSx st/\mapped st/\evaluate(YSx,st)=(r,t) /\j=YcAj st)5268402250320);
[|exact(conj Site(conj M(conj Run eq_refl)))|exact Run|exact Done|exact Work].
intros st j w res u(Reached&Map&Loop& ->)G NZ Tick Body OK;split.
- intros h H;exact(YaYQ(dec_clock st)res u h Map Body OK H).
- destruct res as[exit|];[destruct exit;try(unfold YcAj;destruct(classical_dec _);unfold YcAT;lia);exfalso;eapply Yaa6;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yao YMS st=true)by(unfold Yao;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
exists(YcAj u);split;[exact(YcAl root start Repairs st u r t Reached Map On Body Loop Done)|].
split;[eapply reached_child;[exact Reached|eapply while_next_run;[exact G|exact NZ|lia|exact Body|auto]]|].
split;[exact(YQ _ _ _ _ Body Map)|split;[|reflexivity]].
change(evaluate(While YMS truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop. }
unfold Yaa7;pose proof(YcAU s);unfold YcAj in B;destruct(classical_dec _);lia.
Qed.
Theorem YcAn {F} root(start:state 64 F):
YcAk root start ->
Yb2 root start(Yh guestFn_htab_truncate)(8+Yaa7(2^64)).
Proof.
intro D;apply(YWx root start YcAW(fun _=>None)).
- intros f ps p sh n L Q;discriminate Q.
- change((forall extra,YcAW YMS truncate_body=Some extra ->Yb2 root start YSx(7+extra)) /\True).
split;[intros extra[= <-];exact(YcAm root start D)|exact I].
- vm_compute;reflexivity.
Qed.
End QaJY.

Module QaJZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz Qjc QaJS QcX Qoj.
Lemma YcAo {F}(s t:state 64 F)a e r:evaluate(panLang.Store a e,s)=(None,t) ->
eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;
destruct(eval s e)as[v|];[exists v;reflexivity|discriminate E].
Qed.
End QaJZ.

Module QaJa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJS QaAr QaJW Qh6.










Definition YcAp:=match YaYR with Seq _(Seq p _)=>p|_=>panLang.Skip end.
End QaJa.

Module QMS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz Qjc QaJS QcX Qoj QaJZ QaJa Qmd Qfo.
Definition YDc:=word 64 ->word_lab 64.
Definition YPz(mem:YDc)addr(val:word 64):YDc:=combin.UPDATE addr(Word val)mem.
Lemma YcAq {F}(s t:state 64 F)a e addr val:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->
memory t=YPz(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition YcAr(m:YDc)(tab nodes parent grand:word 64):=
if bool_decide(grand=n2w 0)then(tab+n2w 56)%w else
let left:=YbO nodes grand(n2w 8)in
if bool_decide(theWord(m left)=parent)then left else YbO nodes grand(n2w 16).
Lemma YcAs {F}(s t:state 64 F)tab nodes parent grand sib:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->
Ya s(strlit "g")grand ->Ya s(strlit "s")sib ->
evaluate(YcAp,s)=(None,t) ->memory t=YPz(memory s)(YcAr(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in YcAp in change(evaluate(c,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite G in Run;cbn[ValWord asm.word_cmp]in Run.
unfold YcAr;destruct(bool_decide(grand=n2w 0))eqn:E.
- exact(YcAq s t _ _ _ _(Ybd _ _ _(n2w 56)T) (S:eval s(Var Local(strlit "s"))=_)Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s guard)as[[[w]| |]|]eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _(Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p")with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w))in Read;destruct(eval s lhs)as[[[v]| |]|]eqn:Left;try discriminate Read end.
rewrite P in Read;cbn[ValWord asm.word_cmp]in Read.
pose proof(YaYT s(strlit "g")nodes grand 8(theWord(memory s(YbO nodes grand(n2w 8))))_ N G
ltac:(unfold Yfq;destruct(memory s _);reflexivity)Left)as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(YbO nodes grand(n2w 8)))=parent));injection Read as<-;
[exact(YcAq s t _ _ _ _(YB4 s _ nodes grand(n2w 8)N G) (S:eval s(Var Local(strlit "s"))=_)Run)|
exact(YcAq s t _ _ _ _(YB4 s _ nodes grand(n2w 16)N G) (S:eval s(Var Local(strlit "s"))=_)Run)].
Qed.
End QMS.

Module QaJb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz Qjc QaJS QcX Qoj QMS QaJZ QaJa.
Lemma YcAt {F}(s t:state 64 F)a addr tab off:
Ya s(strlit "t")tab ->eval s a=Some(ValWord addr) ->
evaluate(panLang.Store a(Yez off),s)=(None,t) ->
memory t=YPz(memory s)addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(YcAo _ _ _ _ _ E A)as(v&Read);destruct(Yg0 _ _ _ Read)as(w& ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w)))by(destruct(memory s _);reflexivity).
pose proof(YbF2 s _ tab off _ w T C Read)as ->.
exact(YcAq s t _ _ _ _ A Read E).
Qed.
Definition YcAu(m:YDc)tab nodes parent grand sibling:=
let m1:=YPz m(YbO nodes sibling(n2w 0))grand in
let m2:=YPz m1(YcAr m1 tab nodes parent grand)sibling in
let head:=(tab+n2w 72)%w in let m3:=YPz m2(YbO nodes parent(n2w 0))(theWord(m2 head))in
YPz m3 head parent.
Theorem YcAv {F}(s t:state 64 F)tab nodes parent grand sibling:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->Ya s(strlit "g")grand ->
Ya s(strlit "s")sibling ->evaluate(YaYR,s)=(None,t) ->memory t=YcAu(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(YpG _ _ _ _ Run)as(u&First&Body).
destruct(YpG _ _ _ _ Body)as(v&Second&Next).
destruct(YpG _ _ _ _ Next)as(z&Third&Last).
pose proof(YcAq _ _ _ _ _ _(YB4 s _ nodes sibling(n2w 0)N S)(G:eval s(Var Local(strlit "g"))=_)First)as M1.
pose proof(proj1(Ybj _ _ _ _ First))as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(Ybk key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,Ya s key w ->Ya u key w)by(unfold Ya;intros;rewrite Lu;assumption).
pose proof(YcAs u v tab nodes parent grand sibling(U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S)Second)as M2.
assert(V:forall key w,Ya s key w ->Ya v key w)by(unfold Ya;intros;rewrite Lv;assumption).
pose proof(YcAt _ _ _ _ tab 72(V _ _ T) (YB4 v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P))Third)as M3.
pose proof(proj1(Ybj _ _ _ _ Third))as Lz.
assert(Z:forall key w,Ya s key w ->Ya z key w)by(unfold Ya;intros;rewrite Lz,Lv;assumption).
pose proof(YcAq _ _ _ _ _ _(Ybd z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_)Last)as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End QaJb.

Module QaJc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc.
Definition YV0(m:YDc)tab nodes leaf:=
let head:=(tab+n2w 72)%w in YPz(YPz m(YbO nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma YcAw {F}(s t:state 64 F)tab nodes leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
evaluate(YaY7,s)=(Some(panSem.Return ret),t) ->memory t=YV0(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(YcO _ _ _ _ _ _ Run)as(u&First&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(z&Second&End).
pose proof(YcAt s u _ _ tab 72 T(YB4 s _ nodes leaf(n2w 0)N L)First)as M1.
pose proof(proj1(Ybj _ _ _ _ First))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf))by(cbn[eval];rewrite Lu;exact L).
pose proof(YcAq u z _ _ _ _(Ybd u _ tab(n2w 72)Tu)Le Second)as M2.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(memory z=YV0(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem YcAx {F} (s t:state 64 F)tab nodes leaf p g left right:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
Yfq s nodes leaf 0 p ->Yfq s nodes p 0 g ->Yfq s nodes p 8 left ->Yfq s nodes p 16 right ->
evaluate(YaY6,s)=(None,t) ->memory t=YcAu(memory s)tab nodes p g(if bool_decide(left=leaf)then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
destruct(YaYV _ _ _ _ _ _ _ B L Mp Mg Ml E)as(z&R&Mz).
set(pre:=YaYU s p g left)in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(YaYS,pre))as[[r|]u]eqn:U in R;[discriminate R|].
assert(B0:Ya pre(strlit "nodes")nodes)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact B).
assert(T0:Ya pre(strlit "t")tab)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact T).
assert(L0:Ya pre(strlit "leaf")leaf)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact L).
assert(P0:Ya pre(strlit "p")p)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);apply YaS).
assert(G0:Ya pre(strlit "g")g)by(unfold pre,YaYU;apply Yat;[discriminate|apply YaS]).
assert(S0:Ya pre(strlit "s")left)by apply YaS.
pose proof(YaYW _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U)as ->.
destruct(bool_decide(left=leaf)).
- set(new:=set_var(strlit "s") (ValWord right)pre)in R.
rewrite<-Mz;apply(YcAv new z tab nodes p g right);try(apply Yat;[discriminate|assumption]);[apply YaS|exact R].
- rewrite<-Mz;exact(YcAv pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.

Definition YcAy(m:YDc)tab nodes leaf:=
let index:=fun i off=>theWord(m(YbO nodes i(n2w off)))in
let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in
let sibling:=if bool_decide(left=leaf)then index parent 16 else left in
YV0(YcAu m tab nodes parent grand sibling)tab nodes leaf.
Theorem YcAz {F}(s t:state 64 F)tab nodes leaf val:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s YaY4=Some(ValWord(n2w 0)) ->evaluate(YaY0,s)=(Some(panSem.Return val),t) ->
memory t=YcAy(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64)in Guard;assert(No:negb(bool_decide(test=n2w 0))=false)by reflexivity.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaY6,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(Yio YaY6 eq_refl _ _ _ Rep)). }
pose proof(YcAx _ _ tab nodes leaf _ _ _ _ T B L(YbX6 s nodes leaf 0)(YbX6 s nodes _ 0)(YbX6 s nodes _ 8)(YbX6 s nodes _ 16)Rep)as Mid.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybk(strlit "t")YaY6 eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybk(strlit "leaf")YaY6 eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybk(strlit "nodes")YaY6 eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(YcAw u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End QaJc.

Module QaJd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc.
Lemma YxM(m:YDc)slot addr val:slot<>addr ->YPz m addr val slot=m slot.
Proof. intro D;unfold YPz;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:YDc)addr val:YPz m addr val addr=Word val.
Proof. unfold YPz;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End QaJd.

Module QaJe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd.
Definition YcB0(m:YDc)nodes leaf:=theWord(m(YbO nodes leaf(n2w 0))).
Definition YcB1(m:YDc)nodes leaf parent:=
let left:=theWord(m(YbO nodes parent(n2w 8)))in
if bool_decide(left=leaf)then theWord(m(YbO nodes parent(n2w 16)))else left.
End QaJe.

Module QaJf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe.
Section RepairValues.
Variable P:word 64 ->Prop.












End RepairValues.
End QaJf.

Module QaJg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJf.








Section Parents.
Variable P:word 64 ->Prop.






End Parents.
End QaJg.

Module QaJh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJf QaJe QaJX.
Theorem YcB2 {F}(s t:state 64 F)tab nodes leaf test ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->
evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->
memory t=YV0(YPz(memory s)(tab+n2w 56)%w(n2w 0))tab nodes leaf.
Proof.
intros T B L G Yes E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(Yio(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybj _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
rewrite(YcAw u t tab nodes leaf ret Tu Bu Le E).
rewrite(YcAq s u _ _ _ _(Ybd s _ tab(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Put);reflexivity.
Qed.
End QaJh.

Module QaJi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP.
Definition YcB3(m:YDc)nodes order pos last moved:=
if bool_decide(pos=last)then m else YPz(YPz m(Yfl order pos)moved)(YbO nodes moved(n2w 16))pos.
Theorem YcB4 {F} (s t:state 64 F)tab nodes order pos last moved:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->Yan s tab 48 order ->
memory s(Yfl order last)=panSem.Word moved ->
evaluate(Y2B,s)=(None,t) ->
memory t=YcB3(memory s)nodes order pos last moved.
Proof.
intros T B P C[D Ord]Old Run.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YbWr s last P C)in Run;injection Run as<-;unfold YcB3;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence]. }
rewrite YbX4,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YbX3,s)=(None,t))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(ptr&fin&Read&Next& ->).
change(eval s(Yez 48)=Some ptr)in Read;rewrite(Ydg _ _ _ _ T D Ord)in Read;injection Read as<-.
set(one:=set_var(strlit "order")(ValWord order)s)in*.
destruct(YdU _ _ _ _ _ _ Next)as(v&out&Read&Stores& ->).
assert(Co:Ya one(strlit "count")last)by(apply Yat;[discriminate|exact C]).
change(eval one(panLang.Load One(YbWz(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YbX0 one order _ last(YaS _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as<-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in*.
assert(O:Ya two(strlit "order")order)by(apply Yat;[discriminate|apply YaS]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yat;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yat;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[YbX1 Y2B YaXz site Yh guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbH two u _(Var Local(strlit "moved"))_ _(YbX0 two order _ pos O P2) (YaS _ _ _)First)as(_&Written&Rest).
pose proof(proj1(Ybj _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaS one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbH u out _(Var Local(strlit "pos"))_ _(YB4 u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_&Second&Frame).
unfold YcB3;destruct(bool_decide(pos=last))eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=YPz(YPz(memory s)(Yfl order pos)moved)(YbO nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=YbO nodes moved(n2w 16)))as[->|A];[rewrite put_at;exact Second|rewrite YxM,Frame by exact A].
destruct(decide(x=Yfl order pos))as[->|B'];[rewrite put_at;exact Written|rewrite YxM,Rest by exact B';reflexivity].
Qed.
End QaJi.

Module Qbz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJi.
Definition Yaa(m:YDc)tab off:=theWord(m(tab+n2w off)%w).
Definition YcB5(m:YDc)tab nodes pos last:=
let order:=Yaa m tab 48 in YcB3 m nodes order pos last(theWord(m(Yfl order last))).
Lemma YcB6 {F}(s:state 64 F)tab off v:Ya s(strlit "t")tab ->
eval s(Yez off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold Yez in R;cbn[eval]in R;rewrite(Ybd s _ tab(n2w off)T)in R.
cbn[ValWord mem_load mem_load_f is_wf_shape]in R;destruct(classical_dec _)in R;[assumption|discriminate].
Qed.
Lemma loaded_word(m:YDc)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem YcB7 {F}(s t:state 64 F)tab nodes pos last:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->evaluate(Y2B,s)=(None,t) ->
memory t=YcB5(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold YcB5.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(YbWr s last P C)in Run;injection Run as<-.
unfold YcB3;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite YbX4,evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite P,C in Arm;cbn[ValWord word_cmp]in Arm;rewrite Same in Arm.
change(evaluate(YbX3,s)=(None,t))in Arm;destruct(YdU _ _ _ _ _ _ Arm)as(v&u&Read&_).
exact(YcB6 s tab 48 v T Read). }
apply(YcB4 s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End Qbz.

Module QaJj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJh QaJi Qbz.
Definition YcB8(m:YDc)tab nodes leaf:=
if bool_decide(leaf=Yaa m tab 56)
then YV0(YPz m(tab+n2w 56)%w(n2w 0))tab nodes leaf else YcAy m tab nodes leaf.
Lemma YcB9 {F}(s:state 64 F)tab leaf test:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->
eval s YaY4=Some(ValWord test) ->
test=if bool_decide(leaf=Yaa(memory s)tab 56)then n2w 1 else n2w 0.
Proof.
intros T L G;change(eval s(Cmp Equal(Var Local(strlit "leaf"))(Yez 56))=Some(ValWord test))in G.
cbn[eval]in G;rewrite L in G;unfold Yez in G;cbn[eval]in G;rewrite(Ybd s _ tab(n2w 56)T)in G.
cbn[ValWord mem_load mem_load_f is_wf_shape]in G;destruct(classical_dec _)in G;try discriminate.
unfold Yaa;destruct(memory s(tab+n2w 56)%w)as[w];cbn[theWord word_cmp]in*;destruct(bool_decide(leaf=w));injection G as<-;reflexivity.
Qed.
Theorem YcBA {F}(s t:state 64 F)tab nodes leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->memory t=YcB8(memory s)tab nodes leaf.
Proof.
intros T B L E;destruct(YbXD _ _ _ E)as(_&_&test&_&_&G).
pose proof(YcB9 s tab leaf test T L G)as R;unfold YcB8.
destruct(bool_decide(leaf=Yaa(memory s)tab 56));subst test.
- exact(YcB2 s t _ _ _ _ _ T B L G eq_refl E).
- exact(YcAz s t _ _ _ _ T B L G E).
Qed.
End QaJj.

Module QaJk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz.
Definition YcBB(m:YDc)tab nodes pos leaf:=
let last:=(Yaa m tab 24-n2w 1)%w in
let shuffled:=YcB5 m tab nodes pos last in
YcB8(YPz shuffled(tab+n2w 24)%w last)tab nodes leaf.
Theorem YcBC {F}(s t:state 64 F)tab nodes pos leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "leaf")leaf ->
evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->memory t=YcBB(memory s)tab nodes pos leaf.
Proof.
intros T B P L Run;rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(next&finish&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V.
destruct(eval s(Yez 24))as[value|]eqn:Read;[|discriminate V].
assert(D:memaddrs s(tab+n2w 24)%w)by exact(YcB6 s tab 24 value T Read).
rewrite(Ydg s tab 24(Yaa(memory s)tab 24)T D(loaded_word _ _))in Read;injection Read as<-;injection V as<-.
set(last:=(Yaa(memory s)tab 24-n2w 1)%w)in*;set(start:=set_var(strlit "count")(ValWord last)s)in*.
assert(C:Ya start(strlit "count")last)by apply YaS.
assert(T0:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(B0:Ya start(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(P0:Ya start(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y2B,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(Yio Y2B eq_refl _ _ _ Sh)). }
pose proof(YcB7 _ _ _ _ _ _ T0 B0 P0 C Sh)as Mid.
assert(Cx:Ya x(strlit "count")last)by(unfold Ya;rewrite(Ybk(strlit "count")Y2B eq_refl _ _ _ Sh I);exact C).
assert(Tx:Ya x(strlit "t")tab)by(unfold Ya;rewrite(Ybk(strlit "t")Y2B eq_refl _ _ _ Sh I);exact T0).
destruct(YcO _ _ _ _ _ _ Rest)as(y&Put&Tail).
pose proof(YcAq x y _(Var Local(strlit "count"))_ _(Ybd x _ tab(n2w 24)Tx)Cx Put)as Store.
pose proof(proj1(Ybj _ _ _ _ Put))as Ly.
assert(Ty:Ya y(strlit "t")tab)by(unfold Ya;rewrite Ly;exact Tx).
assert(By:Ya y(strlit "nodes")nodes)by(unfold Ya;rewrite Ly,(Ybk(strlit "nodes")Y2B eq_refl _ _ _ Sh I);exact B0).
assert(Ly':Ya y(strlit "leaf")leaf)by(unfold Ya;rewrite Ly,(Ybk(strlit "leaf")Y2B eq_refl _ _ _ Sh I);apply Yat;[discriminate|exact L]).
change(memory finish=YcBB(memory s)tab nodes pos leaf).
rewrite(YcBA _ _ _ _ _ _ Ty By Ly' Tail),Store,Mid;reflexivity.
Qed.
End QaJk.

Module QaJl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk.
Definition YHn(m:YDc)tab leaf:=
let nodes:=Yaa m tab 40 in let pos:=theWord(m(YbO nodes leaf(n2w 16)))in
YcBB m tab nodes pos leaf.
Definition YcBD:=Dec(strlit "nodes")One(Yez 40)
(Dec(strlit "pos")One(panLang.Load One(YHf(strlit "leaf")(n2w 16)))YaXz).
Lemma YcBE {F}(s:state 64 F)nodes v:
Ya s(strlit "nodes")nodes ->
eval s(panLang.Load One(YHf(strlit "leaf")(n2w 16)))=Some v ->
exists leaf,Ya s(strlit "leaf")leaf/\ v=ValWord(theWord(memory s(YbO nodes leaf(n2w 16)))).
Proof.
intros B Read;destruct(FLOOKUP(locals s)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;
try solve[cbn[YHf eval extra.OPT_MMAP]in Read;rewrite B,L in Read;discriminate].
exists leaf;split;[exact L|];cbn[eval]in Read;rewrite(YB4 s _ nodes leaf(n2w 16)B L)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate.
destruct(memory s(YbO nodes leaf(n2w 16)));injection Read as<-;reflexivity.
Qed.


Lemma YcBF {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->
evaluate(YcBD,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,Ya s(strlit "leaf")leaf/\ memory t=YHn(memory s)tab leaf.
Proof.
intros C T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr&a&Read&Body& ->).
assert(D:memaddrs s(tab+n2w 40)%w)by exact(YcB6 s tab 40 ptr T Read).
set(nodes:=Yaa(memory s)tab 40).
rewrite(Ydg s tab 40 nodes T D(loaded_word _ _))in Read;injection Read as<-.
set(u:=set_var(strlit "nodes")(ValWord nodes)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(pos&z&Slot&Tail& ->).
destruct(YcBE u nodes pos(YaS _ _ _)Slot)as(leaf&L& ->).
set(w:=theWord(memory u(YbO nodes leaf(n2w 16))))in*;set(start:=set_var(strlit "pos")(ValWord w)u)in*.
exists leaf;split;[unfold u,Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;exact L|];change(memory z=YHn(memory s)tab leaf).
apply(YcBC start z tab nodes w leaf(ValWord(n2w 1)));try exact Tail;first[apply YaS|apply Yat;[discriminate|first[apply YaS|exact L|apply Yat;[discriminate|exact T]]]].
Qed.
End QaJl.

Module QaJm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaAw QcN QYL.
Theorem YcBG {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(findst z:state 64 F)leaf,Ya findst(strlit "t")tab/\ Yl findst=Yl s/\leaf<>n2w 0/\
evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\memory t=YHn(memory s)tab leaf.
Proof.
intros Code T Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
assert(W:exists i,val=ValWord i).
{ destruct val as[[i]|fs|lab fs];[exists i;reflexivity| |];
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;discriminate Tail. }
destruct W as[i ->].
pose proof(YyK findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaS.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
apply YbWw in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(Y0J cmpentry cmp _ Ck Compare)as F2.
apply YbWw in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yat;[discriminate|exact Ik]).
destruct(YcBF compared out tab(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Ck)Tc Body)as(leaf&Got&Final).
unfold Ya in Got;rewrite Ic in Got;injection Got as<-.
exists findst,z,i;split;[reflexivity|split;[reflexivity|split;[exact Nonzero|split;[exact Call|]]]].
change(memory out=YHn(memory s)tab i);rewrite Mem in Final;exact Final.
Qed.
End QaJm.

Module QaJn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Q4g QHD Qbf QbW QcV Qat Qa4 QgP Qjc QQM.
Lemma YcBH {F}(s:state 64 F)nodes i key off:
Ya s(strlit "nodes")nodes ->Ya s key i ->
eval s(panLang.Load One(YHf key(n2w off)))=
if classical_dec(memaddrs s(YbO nodes i(n2w off)))then Some(ValWord(Ykd s nodes i off))else None.
Proof.
intros B I;cbn[eval];rewrite(YB4 s key nodes i(n2w off)B I);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[Dom|Missing];try reflexivity.
unfold Ykd;destruct(memory s _);reflexivity.
Qed.
Lemma YcBI {F}(s t:state 64 F)nodes i r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->evaluate(leaf_body,s)=(r,t) ->r<>Some Error ->
YkI s nodes i 24(Ykd s nodes i 24).
Proof.
intros B I Run Good;split;[apply YbX6|].
pose proof(YcBH s nodes i(strlit "n")24 B I)as Read;destruct(classical_dec _)as[D|Missing];[exact D|].
unfold leaf_body,Yh,guestFn_htab_find_leaf in Run;cbn[panLang.body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold YHf in Read;rewrite Read in Run;injection Run as<- <-;contradiction.
Qed.
Lemma YcBJ {F} (s t:state 64 F)nodes i off r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->
evaluate(Assign Local(strlit "n")(panLang.Load One(YHf(strlit "n")(n2w off))),s)=(r,t) ->
Yli r=true ->t=set_var(strlit "n")(ValWord(Ykd s nodes i off))s.
Proof. intros B I E Rep;pose proof(YcBH s nodes i(strlit "n")off B I)as Read.
destruct(classical_dec _)in Read;[eapply YaYX;eassumption|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Read in E;injection E as<- <-;discriminate Rep].
Qed.
Lemma YcBK {F}(s t:state 64 F)nodes i bits r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->
evaluate(leaf_body,s)=(r,t) ->Yli r=true ->
Ykd s nodes i 24<>bits/\
(t=set_var(strlit "n")(ValWord(Ykd s nodes i 8))s \/t=set_var(strlit "n")(ValWord(Ykd s nodes i 16))s).
Proof.
intros B I Bits E Repeats;set(b:=Ykd s nodes i 24)in*.
assert(Good:r<>Some Error)by(intro R;subst;discriminate Repeats).
destruct(YcBI _ _ _ _ _ B I E Good)as[Val Dom].
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHf in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in*.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yat;[discriminate|exact Bits]).
change(set_locals(locals s|+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as<- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yat;[discriminate|exact I]).
destruct(eval u _)as[[[v]|xs|nm xs]|]in Body;try(injection Body as<- <-;discriminate Repeats).
destruct(negb _)in Body.
+left;pose proof(YcBJ u z nodes i 8 r N J Body Repeats)as ->;apply Ya5d;discriminate.
+right;pose proof(YcBJ u z nodes i 16 r N J Body Repeats)as ->;apply Ya5d;discriminate.
Qed.
End QaJn.

Module QaJo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Q4g QHD Qbf QbW QcV Qat Qa4 QgP Qjc QQM QaAv QaJn QMS.
Definition YfS(m:YDc)nodes i off:=theWord(m(YbO nodes i(n2w off))).
Fixpoint check_lookup_tree(depth:nat)(m:YDc)nodes bits(accept:word 64->bool)i:bool:=
if bool_decide(i=n2w 0)then true else
if bool_decide(YfS m nodes i 24=bits)then accept i else
match depth with O=>false|S d=>check_lookup_tree d m nodes bits accept(YfS m nodes i 8) &&
check_lookup_tree d m nodes bits accept(YfS m nodes i 16)end.
Lemma YcBL {F}(s t:state 64 F)nodes bits accept depth i:
Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->
check_lookup_tree depth(memory s)nodes bits accept i=true ->evaluate(YAh,s)=(None,t) ->
exists leaf,Ya t(strlit "n")leaf/\(leaf=n2w 0 \/accept leaf=true).
Proof.
remember(clock s)as fuel;revert s i depth Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i depth ->B K I Check Run;change YAh with(While(YBz(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBz eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yli res=true ->exists child d,Ya u(strlit "n")child/\Ya u(strlit "nodes")nodes/\Ya u(strlit "keybits")bits/\ check_lookup_tree d(memory u)nodes bits accept child=true).
{ intro Rep;destruct(YcBK(dec_clock s)u _ _ _ _ B I K E Rep)as(Diff&Link).
assert(Other:bool_decide(YfS(memory s)nodes i 24=bits)=false).
{ destruct(bool_decide(YfS(memory s)nodes i 24=bits))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(Diff Q)|reflexivity]. }
destruct depth as[|d];cbn[check_lookup_tree]in Check;rewrite Zero,Other in Check;try discriminate Check.
apply Bool.andb_true_iff in Check as[L H];destruct Link as[->| ->].
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child,d end.
all:split;[apply YaS|split;[apply Yat;[discriminate|exact B]|split;[apply Yat;[discriminate|exact K]|first[exact L|exact H]]]]. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&d&J&B' &K' &Ch);exact(IH _ Step u child d eq_refl B' K' J Ch Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWt _ _(strlit "n")ltac:(discriminate)E);exact I|right].
pose proof(YbXI(dec_clock s)u _ _ _ _ B I K(YcBI(dec_clock s)u _ _ _ B I E ltac:(discriminate))E)as Same.
assert(At:bool_decide(YfS(memory s)nodes i 24=bits)=true)by(apply bool_decide_spec;exact Same).
destruct depth;cbn[check_lookup_tree]in Check;rewrite Zero,At in Check;exact Check.
Qed.
End QaJo.

Module QaJp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Q4g QHD Qbf QbW QcV Qat Qa4 QgP Qjc QQM QaJo Qbz Qn8 QYL QcN Qay QaH.
Lemma YcBM {F}(s:state 64 F)tab off v:
Ya s(strlit "t")tab ->eval s(Yez off)=Some v ->v=ValWord(Yaa(memory s)tab off).
Proof.
intros T R;pose proof(YcB6 _ _ _ _ T R)as D;rewrite(Ydg s tab off _ T D(loaded_word _ _))in R;injection R as<-;reflexivity.
Qed.
Definition YcBN depth m tab accept:=
check_lookup_tree depth m(Yaa m tab 40) ((Yaa m tab 0)*n2w 8)%w accept(Yaa m tab 56).
Theorem YcBO {F}(s t:state 64 F)tab ret depth accept:
Ya s(strlit "t")tab ->YcBN depth(memory s)tab accept=true ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i/\(i=n2w 0 \/accept i=true).
Proof.
intros T Check E;set(bytes:=Yaa(memory s)tab 0);set(nodes:=Yaa(memory s)tab 40);set(root:=Yaa(memory s)tab 56).
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval s(Yez 0))as[v|]eqn:V;[|discriminate Read].
pose proof(YcBM _ _ _ _ T V)as ->;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Yez 40)=Some ptr)in Read;pose proof(YcBM one tab 40 ptr ltac:(apply Yat;[discriminate|exact T])Read)as ->.
clear Read;change(Yaa(memory one)tab 40)with nodes in*;set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Yez 56)=Some i)in Read;pose proof(YcBM two tab 56 i ltac:(repeat(apply Yat;[discriminate|]);exact T)Read)as ->.
change(Yaa(memory two)tab 56)with root in*;set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydq YAh(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y8D(strlit "t")YAh eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YcBL entry u nodes(bytes*n2w 8)%w accept depth root
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Check Loop)as(leaf&L&Good).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QaJp.

Module QaJq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QaJS QaJT QaJW QaJX QaAz QMS QaJY QaJm QaJl Qbz QaJp.
Fixpoint check_rollback_run(passes depth:nat)(m:YDc)tab(saved:word 64):bool:=
if w2n(Yaa m tab 24)<=? w2n saved then true else
match passes with O=>false|S remaining=>YcBN depth m tab
(fun leaf=>check_rollback_run remaining depth(YHn m tab leaf)tab saved)end.
Lemma YcBP {F}(s:state 64 F)tab saved v:
Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
eval s YMS=Some(ValWord v) ->v<>n2w 0 ->
(w2n(Yaa(memory s)tab 24)<=?w2n saved)=false.
Proof.
intros T N G NZ;destruct(YcAV s v G NZ)as(tab' &n' &current&T' &N' &Dom&Cell&Above).
unfold Ya in T',N';rewrite T in T';rewrite N in N';injection T' as<-;injection N' as<-.
unfold Yaa;unfold Yj in Cell;rewrite Cell;apply N.leb_gt;exact Above.
Qed.
Lemma YcBQ {F}(s u finish:state 64 F)tab saved depth n r:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->Yao YMS s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YSx,s)=(r,finish) ->r<>Some TimeOut ->
YcBN depth(memory s)tab(fun leaf=>check_rollback_run n depth(YHn(memory s)tab leaf)tab saved)=true ->
Ya u(strlit "t")tab/\Ya u(strlit "n")saved/\ check_rollback_run n depth(memory u)tab saved=true.
Proof.
intros M T N On Body Loop Done Checked.
destruct(Yb6d truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Ybv3 YMS truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&C&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(YcBG entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst&z&leaf&Tf&Ff&NZ&Lookup&Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
rewrite<-Me,<-Mf in Checked;destruct(YcBO _ _ _ _ depth _ Tf Checked Lookup)as(i&Val&Good);injection Val as<-.
destruct Good as[Z|Paid];[contradiction|];rewrite Mf in Paid;rewrite<-Result in Paid.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|rewrite Out;exact Paid]].
Qed.
Theorem YcBR {F}(s t:state 64 F)tab saved passes depth r k:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->check_rollback_run passes depth(memory s)tab saved=true ->
evaluate(YSx,s)=(r,t) ->r<>Some TimeOut ->source_work YI YSx s=Some k ->
k<=Yaa7(N.of_nat passes).
Proof.
intros M T N Check Run Done Work;unfold Yaa7.
eapply(Ynt YI YMS truncate_body
(fun st j=>mapped st/\Ya st(strlit "t")tab/\Ya st(strlit "n")saved/\evaluate(YSx,st)=(r,t) /\
exists n,j=N.of_nat n/\check_rollback_run n depth(memory st)tab saved=true)5268402250320);
[|exact(conj M(conj T(conj N(conj Run(ex_intro _ passes(conj eq_refl Check))))))|exact Run|exact Done|exact Work].
intros st j v res u(Map&Tb&Sv&Loop&n& -> &Check0)G NZ Tick Body OK.
pose proof(YcBP st tab saved v Tb Sv G NZ)as Enabled;destruct n as[|n];cbn[check_rollback_run]in Check0;rewrite Enabled in Check0;try discriminate.
split;[intros h H;exact(YaYQ(dec_clock st)res u h Map Body OK H)|].
destruct res as[exit|];[destruct exit;try lia;exfalso;eapply Yaa6;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(v=n2w 0))=true)by(destruct(bool_decide(v=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yao YMS st=true)by(unfold Yao;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
destruct(YcBQ st u t tab saved depth n r Map Tb Sv On Body Loop Done Check0)as(Tu&Nu&Ch).
exists(N.of_nat n);split;[lia|split;[exact(YQ _ _ _ _ Body Map)|split;[exact Tu|split;[exact Nu|split;[|exists n;auto]]]]].
change(evaluate(While YMS truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;
rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
End QaJq.

Module QaJr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Q4g QHD Qbf QbW QcV Qat Qa4 QgP Qjc QQM QaAv QaJn QMS QQ QaE QaJo QaJp QaJq Qbz QaJl QsB.
Fixpoint lookup_max(depth:nat)(m:YDc)nodes bits(visit:word 64->option nat)i:option nat:=
if bool_decide(i=n2w 0)then Some O else
if bool_decide(YfS m nodes i 24=bits)then visit i else
match depth with O=>None|S d=>
match lookup_max d m nodes bits visit(YfS m nodes i 8),lookup_max d m nodes bits visit(YfS m nodes i 16)with
|Some lo,Some hi=>Some(Nat.max lo hi) |_,_=>None end end.
Lemma YcBS depth m nodes bits visit accept:
forall i n budget,(forall leaf k,visit leaf=Some k ->(k<=budget)%nat ->accept leaf=true) ->
lookup_max depth m nodes bits visit i=Some n ->(n<=budget)%nat ->check_lookup_tree depth m nodes bits accept i=true.
Proof.
induction depth as[|d IH];intros i n budget Good Run Le;cbn[lookup_max]in Run;cbn[check_lookup_tree];
destruct(bool_decide(i=n2w 0));[reflexivity| |reflexivity|];destruct(bool_decide(YfS m nodes i 24=bits));try exact(Good i n Run Le);try discriminate Run.
destruct(lookup_max d m nodes bits visit(YfS m nodes i 8))as[a|]eqn:A;[|discriminate Run].
destruct(lookup_max d m nodes bits visit(YfS m nodes i 16))as[b|]eqn:B;[|discriminate Run].
injection Run as<-;apply Bool.andb_true_iff;split;[eapply IH;[exact Good|exact A|lia]|eapply IH;[exact Good|exact B|lia]].
Qed.
Fixpoint rollback_pass_bound(fuel depth:nat)(m:YDc)tab(saved:word 64):option nat:=
if w2n(Yaa m tab 24)<=?w2n saved then Some O else
match fuel with O=>None|S remaining=>
option_map S(lookup_max depth m(Yaa m tab 40)((Yaa m tab 0)*n2w 8)%w
(fun leaf=>rollback_pass_bound remaining depth(YHn m tab leaf)tab saved)(Yaa m tab 56))end.
Lemma YcBT fuel depth:
forall m tab saved n budget,rollback_pass_bound fuel depth m tab saved=Some n ->(n<=budget)%nat ->
check_rollback_run budget depth m tab saved=true.
Proof.
induction fuel as[|fuel IH];intros m tab saved n budget Run Le;cbn[rollback_pass_bound]in Run;
destruct budget as[|budget];cbn[check_rollback_run];destruct(w2n(Yaa m tab 24)<=?w2n saved);try reflexivity;try discriminate Run.
all:destruct(lookup_max depth m _ _ _ _)as[res|]eqn:Res;try discriminate Run;injection Run as<-;try lia.
unfold YcBN;eapply(YcBS depth m _ _ _ _ _ res budget);[|exact Res|lia].
intros leaf k Recur K;exact(IH _ _ _ _ _ Recur K).
Qed.
End QaJr.

Module Qju.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import QiN QY QcZ Qfa Qba QMS Qbz.
Definition YcBU {F}(s:state 64 F)key:option(word 64):=
match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames(depth:nat)(m:YDc)(ev rec:word 64):option(list(word 64*word 64)):=
match depth with O=>None|S rest=>
if bool_decide(Yaa m rec 16=n2w 0)then Some[(ev,rec)]else
option_map(cons(ev,rec))(read_frames rest m(theWord(m rec))(Yaa m rec 8))end.
Lemma YcBV {F} depth(s:state 64 F)ev rec fs:
read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn[read_frames]in Run;[discriminate Run|].
destruct(bool_decide(Yaa(memory s)rec 16=n2w 0))eqn:Root.
- injection Run as<-;constructor;apply bool_decide_spec in Root;unfold Yj;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(Yaa(memory s)rec 8))as[tail|]eqn:Next;[|discriminate Run].
injection Run as<-;eapply(spill_child _ ev rec _ _(Yaa(memory s)rec 16)(Yaa(memory s)rec 40)).
+intro E;assert(Same:bool_decide(Yaa(memory s)rec 16=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
+repeat split;apply loaded_word.
+exact(IH _ _ _ Next).
Qed.
Lemma YcBW {F}(s:state 64 F)ev rec fs:
spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;
destruct depth as[|depth];cbn[List.length]in Enough;try lia;cbn[read_frames].
- unfold Yaa,Yj in*;rewrite K;reflexivity.
- destruct Link as(P&R&K&M);unfold Yaa,Yj in*;rewrite P,R,K;cbn[theWord].
destruct(bool_decide(kind=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition YcBX(m:YDc)(f:word 64*word 64):=
w2n(Yaa m(fst f)64)+w2n(Yaa m(fst f)192)+1+
(if((w2n(Yaa m(snd f)32)=?0) &&negb(w2n(Yaa m(fst f)104)=?0))then 1 else 0).
Definition YcBY(m:YDc)fs:=List.fold_right(fun f n=>YcBX m f+n)0 fs.
Lemma YcBZ {F}(s:state 64 F)p off:w2n(Yaa(memory s)p off)=Ybi s p off.
Proof. unfold Yaa,Ybi,Yj;destruct(memory s _);reflexivity. Qed.
Lemma YcBa {F}(s:state 64 F)fs:YcBY(memory s)fs=Ygz s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(YcBX(memory s)f+YcBY(memory s)fs=YGA s f+Ygz s fs).
unfold YcBX,YGA,Yhd;rewrite !YcBZ,IH;reflexivity. Qed.
Definition Yze {F} depth(s:state 64 F):=
match YcBU s(strlit "ev"),YcBU s(strlit "cur_cont")with
|Some ev,Some rec=>option_map(YcBY(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem Y1N {F}(s:state 64 F)n:
Yft s n<->exists depth,Yze depth s=Some n.
Proof.
split.
- intros(ev&rec&fs&E&R&Chain& ->);exists(length fs);unfold Yze,YcBU;rewrite E,R;cbn[ValWord].
rewrite(YcBW _ _ _ _ Chain _(Nat.le_refl _));cbn[option_map];rewrite YcBa;reflexivity.
- intros(d&Run);unfold Yze,YcBU in Run.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate Run;
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Run;
destruct(read_frames d(memory s)ev rec)as[fs|]eqn:Trace;try discriminate Run.
injection Run as<-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(YcBV _ _ _ _ _ Trace)|apply YcBa]]].
Qed.
End Qju.

Module QaJs.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q QaJG QaDg QIj Q2m QHq QFi QHr QHw QaJN Qn0 Q19 Qaj QG1 QjJ QjC Qat QU Qaa Qi0 QzN QDg Qbi QbW Qa4y Qau Qqf QaJY QaJW QaJS Qjc QY Qa4 QPF QP3 QgM QaJO QaJc QMS QaAz Qak Qaw QaJX.
Import words.

Import QaJq Qbf QaE Qat QaJr QpD QO8 Qju Qbz Qba Qbn Qd9 QdL Qjv QBN Qap Qk4 QbY Q9s.
Import alignment.
Import Parameters.
Definition YcBb fs(test:word 64->bool):=List.forallb(fun f:word 64*word 64=>
List.forallb(fun off=>test(fst f+n2w off)%w)YaxW&&List.forallb(fun off=>test(snd f+n2w off)%w)YaxV)fs.
Lemma YcBc fs test:YcBb fs test=true<->YVG fs(fun a=>test a=true).
Proof.
unfold YcBb,YVG,YaxY,YaxX;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _)L off In')|exact(proj1(List.forallb_forall _ _)R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition YcBd(ev rec:word 64)tail:=
let below:=w2n rec+104 in
(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev&&(below<=?w2n ev) &&
YcBb tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma YcBe ev rec tail:YcBd ev rec tail=true<->Yjf ev rec tail.
Proof.
unfold YcBd,Yjf,YH,YaxR;rewrite !Bool.andb_true_iff,!N.leb_le,YcBc.
unfold YVG,YaxY,YaxX;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;
setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition YcBf ev rec tail(base:word 64)cap:=
(w2n base+32*cap<?dimword 64) &&YcBb((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma YcBg ev rec tail base cap:YcBf ev rec tail base cap=true<->YbTz ev rec tail base cap.
Proof.
unfold YcBf,YbTz,Ylw;rewrite Bool.andb_true_iff,N.ltb_lt,YcBc;
unfold YVG,YaxY,YaxX;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition YcBh(m:QMS.YDc) (scratch:word 64)ev rec tail:=
let base:=Yaa m ev 8 in let sp:=Yaa m ev 16 in let cap:=w2n(Yaa m ev 232)in
YcBf ev rec tail base cap&&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma YcBi {F}(s:state 64 F)ev rec tail hp fp scratch:
YaL s hp fp scratch ->YbI hp fp scratch ->YcBh(memory s)scratch ev rec tail=true ->YR1 s ev rec tail.
Proof.
intros(_&Fp&Sp) (_&_&_&Order&_)H;unfold YcBh in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,YcBg in H.
exists(Yaa(memory s)ev 8),(Yaa(memory s)ev 16),(Yaa(memory s)ev 232).
destruct H as((((R&Bound) &Pos) &Cap) &Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End QaJs.

Module QaJt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q QaJG QaDg QIj Q2m QHq QFi QHr QHw QaJN Qn0 Q19 Qaj QG1 QjJ QjC Qat QU Qaa Qi0 QzN QDg Qbi QbW Qa4y Qau Qqf QaJY QaJW QaJS Qjc QY Qa4 QPF QP3 QgM QaJO QaJc QMS QaAz Qak Qaw QaJX.
Import words.

Import QaJq Qbf QaE Qat QaJr QpD QO8.
Definition YcBj n:=8+Yaa7(N.of_nat n).
Theorem YcBk {F}(s t:state 64 F)tab saved depth r k n:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
check_rollback_run n depth(memory s)tab saved=true ->
evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->k<=YcBj n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride")One(Yez 8)(Seq YSx(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t))in Run.
assert(A:forall v,eval s(Yez 8)=Some v ->forall u o h,
evaluate(Seq YSx(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride")v s)=(o,u) ->o<>Some TimeOut ->
source_work YI(Seq YSx(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->
h<=1+Yaa7(N.of_nat n)+(1+operand_steps(panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply YaIX;intros exit last j;apply(YcBR(set_var(strlit "stride")v s)last tab saved n depth exit j M);
[apply Yat;[discriminate|exact T]|apply Yat;[discriminate|exact N]|exact Calc]. }
pose proof(YqP _ _ _ _ s t r k _ A Run Done Work)as Bound.
change(k<=5+(1+Yaa7(N.of_nat n)+2))in Bound;unfold YcBj;lia.
Qed.
Theorem YcBl {F}(s t:state 64 F)tab saved fuel depth r k n:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
rollback_pass_bound fuel depth(memory s)tab saved=Some n ->
evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->k<=YcBj n.
Proof. intros M T N Calc;apply(YcBk s t tab saved depth r k n M T N).
exact(YcBT _ _ _ _ _ _ _ Calc(Nat.le_refl _)). Qed.
End QaJt.

Module QyA.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q QaJG QaDg QIj Q2m QHq QFi QHr QHw QaJN Qn0 Q19 Qaj QG1 QjJ QjC Qat QU Qaa Qi0 QzN QDg Qbi QbW Qa4y Qau Qqf QaJY QaJW QaJS Qjc QY Qa4 QPF QP3 QgM QaJO QaJc QMS QaAz Qak Qaw QaJX.
Import words.

Import QaJq Qbf QaE Qat QaJr QpD QO8 Qbe QyY Qju QaJs Qbz Qep QQa QCm QCp QaFg QBR Qbn QbY Q9s Qba QqN QaJt.
Import Parameters.
Definition YcBm {F}(s:state 64 F)depth ev rec tail:=
YcBU s(strlit "ev")=Some ev/\YcBU s(strlit "cur_cont")=Some rec/\
read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma YcBn {F}(s:state 64 F)ev rec tail:
YaK s ev rec tail ->exists d,YcBm s d ev rec tail.
Proof.
intros(E&R&Chain);exists(length((ev,rec)::tail));unfold YcBm,YcBU;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(YcBW _ _ _ _ Chain _(Nat.le_refl _)).
Qed.




Definition YcBo {F} depth(s:state 64 F)n:=match Yze depth s with Some m=>m<?n|None=>false end.
End QyA.

Module QaJu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import Qa7r Qa7z Qm3 QG Qa7q.
Import alist.
Import Qa80 Qaf.
Local Opaque Yi.
Import Qa81 QaN.
Fixpoint has_buffer(p:prog 64):bool:=YbGV p||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_buffer b
|Seq a b|If _ a b=>has_buffer a||has_buffer b
|_=>false end.
Fixpoint buffer_spine(p:prog 64):bool:=match p with
|Dec _ _ _ b=>buffer_spine b
|DecCall _ _ _ _ b=>(negb(YbGV p) ||negb(has_buffer b)) &&buffer_spine b
|Seq a b=>negb(has_buffer a) &&buffer_spine b
|If _ a b=>negb(has_buffer a||has_buffer b)
|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_buffer b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d))in(negb(has_buffer p) ||bool_decide(fst d=strlit "_node_rlp_finish")) &&buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->
(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YcBp {F} (u:state 64 F)p s:caller_path YbGV YbEy u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YcBq {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbGV YbEy u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_buffer p=false ->YcBq post p s.
Proof. intros Missing u P;pose proof(YcBp u p s P);congruence. Qed.
Lemma YcBr p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn[has_buffer buffer_spine];try reflexivity;
repeat match goal with|-context[match ?o with _=>_ end]=>destruct o as[o|] ||destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false|-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End QaJu.

Module QaJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import Qa7r Qa7z Qm3 QG Qa7q.
Import alist.
Import Qa80 Qaf.
Local Opaque Yi.
Import Qa81 QaN QaJu QaJH.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_finish)st ->
YcBq post(Yh guestFn__node_rlp_finish)st.
Definition spine_fact p s:=buffer_spine p=true/\YcBq post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(YcBr p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_buffer p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite Yc9y in D;injection D as _<- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YP _ _ C _ _ R)as Code;destruct H;cbn[buffer_spine]in Sp.
+split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+apply andb_true_iff in Sp as[_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+apply off_spine,Bool.negb_true_iff,Sp.
+apply off_spine;cbn[has_buffer YbGV];apply Bool.negb_true_iff,Sp.
+apply off_spine,Bool.negb_true_iff,Sp.
+apply andb_true_iff in Sp as[Safe S];destruct(YbGV(DecCall key sh f args q))eqn:Marked.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.


End Transfers.
End QaJv.

Module QaJw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Ql8 Qag Qp9 Qa7q Qn3 Qa84 QcX Qa80 Qaf QaJv QaJu Qa83 QaN.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path YbGV YbEy dest.




Lemma YcBs {F} (dest s:state 64 F):buffer_suffix dest YbGY s ->
FLOOKUP(locals dest)Yxp=FLOOKUP(locals s)Yxp.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ YbEy _|-_=>inversion H;subst end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence||discriminate.
Qed.
End QaJw.

Module QaJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Ql8 Qag Qp9 Qa7q Qn3 Qa84 QcX Qa80 Qaf QaJv QaJu Qa83 QaN QaJw QpE QpY Qoj.



Definition YcBt {F}(s:state 64 F)(e:exp 64):option(word 64):=
match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.


Lemma YcBu {F}(s:state 64 F)e w:eval s e=Some(ValWord w) ->YcBt s e=Some w.
Proof. intro E;unfold YcBt;rewrite E;reflexivity. Qed.
End QaJx.

Module QaJy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Ql8 Qag Qp9 Qa7q Qn3 Qa84 QcX Qa80 Qaf QaJv QaJu Qa83 QaN QaJw.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=
match p with
|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end
|Seq first tail=>match evaluate(first,s)with(None,u)=>finish_prefix_payload tail u|_=>None end
|DecCall _ _ _ _ _=>FLOOKUP(locals s)Yxp
|_=>None end.
End QaJy.
