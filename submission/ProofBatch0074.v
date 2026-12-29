From Candidate Require Import ProofBatch0069 ProofBatch0073 ProofBatch0053 ProofBatch0014 ProofBatch0013 ProofBatch0045 ProofBatch0006 ProofBatch0011 ProofBatch0002 ProofBatch0000 ProofBatch0024 ProofBatch0012 ProofBatch0007 ProofBatch0039 ProofBatch0047 ProofBatch0054 ProofBatch0032 ProofBatch0065 ProofBatch0040 ProofBatch0003 ProofBatch0046 ProofBatch0034 ProofBatch0037 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0036 ProofBatch0044 ProofBatch0052 ProofBatch0018 ProofBatch0001 ProofBatch0068 ProofBatch0070 ProofBatch0022 ProofBatch0035 ProofBatch0055 ProofBatch0056 ProofBatch0049 ProofBatch0025 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0020 ProofBatch0051 ProofBatch0041 ProofBatch0057 ProofBatch0005 ProofBatch0062 ProofBatch0026 ProofBatch0058 ProofBatch0010 ProofBatch0009 ProofBatch0004 ProofBatch0063 ProofBatch0064 ProofBatch0067 ProofBatch0061 ProofBatch0071 ProofBatch0059 ProofBatch0019 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QEV.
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
Import Qcc Qre QVr QeQ Qwt Qrm QmK Qb0 Qam QcH QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeD Qcr Qd6 QaS QuB Qem Qdf QqK Qac QPl Qbo Qay Qdb Qbl Qdq Qev Qdw Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YeaN {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(YsW,s)=(None,t) ->
YbP s bo arr pl rows n bs cell ->
YbP t bo arr pl rows n bs cell.
Proof.
intros M Run C.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&
Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s/\memory last a=memory s a)
by(intros a Safe;exact(YWW en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(YeCO s(set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H
ltac:(unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G)
(conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End QEV.

Module QUV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo.
Import QNB Qcz QF7 QmP Qav QrW ProtectedGlobal QcG QeD Qq4 Qab.
Import Qou Qd6 QaZH Qg9 QZ QY.
Theorem YeaO {F}(start s t:state 64 F)lower v bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ynk s ->
evaluate(Ynk,s)=(Some(panSem.Return v),t) ->YIH s bo arr idx ->YIH t bo arr idx.
Proof.
intros M B U P Cut At Run(hp&buf&bs&tab&H&Sk&Low&OutGap&Fields&Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ refine(YkR Ycr8 start s Ynk lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base&fp&sp&Ptr&Order).
destruct Ptr as(Heap&Fp&Sp);unfold Yo in H;rewrite H in Heap;injection Heap as<-.
assert(Ptr:YaL s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_&Slot&Floor&Gap&Fit&Sep&Shape).
destruct(Ycrf s t hp fp sp v bs Ms Ptr Order ltac:(lia)Run)as(fin&New&Ordered&Grow&_).
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(Yap _ _ Stable(_,s)(proj1 Ms)(eq_refl:keeps_key sk_key Ydj Ynk=true)_ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Ext&Hi) &V);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")YcxT Ynk=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+intros j w Member;destruct(V _ _ Member)as(Size&Dm&Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite Yq;[lia|pose proof(w2n_lt hp);lia]).
destruct(Ycrf s t hp fp sp v(bo+n2w j)%w Ms Ptr Order Room Run)as(_&_&_&_&Word);unfold Yj;rewrite Word;exact Cell.
- apply(Ycvo t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Qq4.Ycw4 s t hp bs tab _(conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+exact(Yap _ _(proj1 QrW.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bs")Ydj Ynk=true)_ _ Run).
+exact Dom.
+exact Byte.
+intros a _ Inside;destruct(Ycrf s t hp fp sp v a Ms Ptr Order Inside Run)as(_&_&_&_&Word);exact Word.
Qed.
End QUV.

Module QiK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8.
Section Transactions.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition YkF(s:state 64 F):=
YIH s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.




End Transactions.
End QiK.

Module QJQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Local Abbreviation builder:=BuilderKeyBuffer.



Section Run.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qc1.fresh_tx_call.
Definition YeaP(mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,
w2n arr+128<=floor/\w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\
YaZ mid bs pl rows n bo arr tx log(builder keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.


End Run.
End QJQ.

Module Qxr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh1:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbP.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).

Import QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ QjP Qch Qbr Qdu.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkF bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaP bo arr pl rows n bs cells).
Lemma YeaQ(s t:state 64 F):mapped s ->Yl t=Yl s ->inv s ->inv t.
Proof.
intros M E(Out&C);split.
- exact(Ye8F s t bo arr(n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Out).
- intros c H;exact(YyP s t bo arr pl rows n bs c M E(C c H)).
Qed.












End Stages.
End Qxr.

Module QB4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qbq QDT Qhu QaP Qbw QaN Qag QaU Qac.
Open Scope N_scope.
Local Opaque evaluate.

 
Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variables(mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=
if mark p then True else match p with
|Seq a b=>YdW root start P a/\spine_ok b
|Dec _ _ _ b=>spine_ok b
|DecCall k sh f args q=>YcE root start P(DecCall k sh f args q)f args/\spine_ok q
|_=>True end.
Theorem YeaR u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[spine_ok]in Ok;rewrite Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End Spine.
End QB4.

Module Qaye.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg QacV QacU QiW QIl QaF QacX QacZ Qaca QOg QSJ Qbc QaiL.
Theorem YeaS input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
(YWN j/\ j<>64/\ j<>184) ->Ygb en(child+n2w j)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdbS en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9l input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdbT en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykt en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHb owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YRJ en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qaye.

Module Qayf.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb QaiM Qaye Qd8 QaiL.
Theorem YeaT input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
YmJ j ->Ygb en(child+n2w j)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:YWN j/\ j<>64/\ j<>184)by(unfold YmJ in J;unfold YWN;cbn;intuition lia).
destruct(YeaS input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Safe OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(unfold YmJ in J;intuition lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qayf.

Module Qayg.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb QaiM Qaye Qd8 QaiL QlN Qayf QbM Qda.
Theorem YeaU input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
Ygb en(child+n2w 8)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yad en child ->Yad ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YiL en ended child);[| |exact Buf].
- apply(Yb6C YaI en ended(Ydt false rv));[exact(YP _ _(YP _ _ Cs _ _ Sys)_ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(YeaT input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp&sp&Fp&Sp&Bound) &Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold YmJ in J;rewrite Yq in Bound|- *by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End Qayg.

Module Qayh.
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qmb QJ7 Qabn Q7P Qxz QbO Qpx Qzo Qbv Qe0 Qac0 Q6U Qfc Qe3 Qr6 QNE Q5X QE7 Qjs Qdk QL8 Qf8 QdQ Qbn QWn QacT Qks Qyh QvT QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 Qab QaF Qacc.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaiQ.
End Qayh.

Module Qayi.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.




Import QaEu.

Import Qjq QiW QaMt Qabu QT1 Qi1.


Import Qvf QBu QbU Qfa Qwr Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QgN QI2 QcZ Qab QMH QhR QPY QaAA QjD Qax Qbl QaP Qbx Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QSH QA4 QPK QaYS QacJ Qg7 Qch Qaa Qad Qbi Qae QAn QaA Qbh QwM QbE QaF Qfc QaK QVa Qap QCW Qe3 QZ Qgp QgH QoQ Qcg QcA QiT Qkg QL9 Qpm QaiI QbM.
Theorem YeaV input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\YiG s child rec.
Proof.
intros D start U P Site Time.
destruct(Ydh7 input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YWn op z ret Run)as Tick;pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdbJ op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Buf).
destruct S as(Es&_);change(YF(Yl s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
change(Yad(Yl s)ch);now rewrite End.
Qed.
End Qayi.

Module Qayj.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.




Import QaEu.

Import Qjq QiW QaMt Qabu QT1 Qi1.


Import Qvf QBu QbU Qfa Qwr Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QgN QI2 QcZ Qab QMH QhR QPY QaAA QjD Qax Qbl QaP Qbx Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QSH QA4 QPK QaYS QacJ Qg7 Qch Qaa Qad Qbi Qae QAn QaA Qbh QwM QbE QaF Qfc QaK QVa Qap QCW Qe3 QZ Qgp QgH QoQ Qcg QcA QiT Qkg QL9 Qpm QaiI QbM Qff.
Theorem YeaW input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\YiG s child rec/\ Yj s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(Ydh7 input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YWn op z ret Run)as Tick;pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdbI op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Zero&Buf).
pose proof S as(Es&_);change(YF(Yl s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(Yad(Yl s)ch);now rewrite End.
- change(Yj(Yl s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qayj.

Module Qayk.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qd4 Qgy QBo QaF Qcg QgH Qb7 Qch Qbr QaL QaN QaB.
Lemma YeaX {F}(s u:state 64 F)ev rec:
code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
caller_path(Ykz "frame_start")Ycg u prepared s ->Ya3 u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO s last rec C R Snap)as(G&Keep).
apply(YhZ last u ev rec(eq_sym Same)).
assert(W:forall i,i<=232 ->Yj last ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
Qed.
End Qayk.

Module Qayl.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qd4 Qgy QBo QaF Qcg QgH Qb7 Qch Qbr QaL QaN QaB Qayk Qd8 Qpm QbM QqT.
Lemma YeaY {F}(s u:state 64 F)ev rec:
code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->YiG s ev rec ->
caller_path(Ykz "frame_start")Ycg u prepared s ->YiG u ev rec.
Proof.
intros C Fr Gap(Stack&Buf)Path;split;[exact(YeaX s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev&R&_);destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO s last rec C R Snap)as(G&Keep).
apply(Yen last u ev(eq_sym Same));apply(YiL s last ev);[now rewrite G| |exact Buf].
intros i I;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
unfold YmJ in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma YeaZ {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiG s ev rec ->YjL s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->YiG t ev rec.
Proof.
intros M Fr Gap(Stack&Buf)Quiet Run;split;[exact(YdCG s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev&Cur&Em&_);exact(YdeH s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
Qed.
End Qayl.

Module Qaym.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qd4 Qgy QBo QaF Qcg QgH Qb7 Qch Qbr QaL QaN QaB Qayk Qd8 Qpm QbM QqT Qff.
Lemma Yeaa {F}(s u:state 64 F)ev rec:
code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ykz "frame_start")Ycg u prepared s ->Yj u ev 32=Yj s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO s last rec C Cur Snap)as(G&Keep).
unfold Yj;rewrite<-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yeab {F}(s t:state 64 F)child rec ret:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t child 32=Yj s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(YdAB s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End Qaym.

Module Qayn.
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
Import Qag Qac QT QN Qa5 QcL Qas QaH Qaq QZ Qah Qax Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 QbZ QbF Qeh Qxk QQ Qab Qay QFn Qaj Qb7 QaL Qap QY Qad QG QJ Qaa.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
 


Example frame_start_ws:forallb(Qah.entry_ok(strlit "ws")Ynj)(functions guestAst) &&
Qah.keeps_key(strlit "ws")Ynj(Yh guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma Yeac {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yap _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>
fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qci.callees(Ynw f))a)acc acc)end.
Definition Yead:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition Yeae f:=existsb(fun h=>bool_decide(h=f))Yead.
Example exc_cur_cont:forallb(Qah.entry_ok(strlit "cur_cont")Yeae)(functions guestAst) &&
Qah.keeps_key(strlit "cur_cont")Yeae Ymy=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qah.entry_ok(strlit "heap_ptr")Yeae)(functions guestAst) &&
Qah.keeps_key(strlit "heap_ptr")Yeae Ymy=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yeaf {F}(s t:state 64 F)child rec ret:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdA9 s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(YdA9 s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:Ybh st)by(unfold Ybh;rewrite Gst;exact Empty).
pose proof(f_equal(@Yy F)Res)as R.
assert(KG:forall key,Qah.keeps_key key Yeae Ymy=true ->forallb(Qah.entry_ok key Yeae)(functions guestAst)=true ->
FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(Yap _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+intros a La.
assert(Act:Yd0b st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:YeC child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;
repeat destruct I as[<-|I];try contradiction;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yd0d st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_&_&Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb&Cb&Hb).
destruct(YJD before last rec ret Cb Tail)as(Gl&Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_&Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
 
Definition Yeag {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\
FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
memaddrs y=memaddrs x/\be y=be x.
End Qayn.

Module Qayo.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Lemma Yeah {F}(en:state 64 F)hp tab key segments records zones cell:
YcM en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall x,Ycy key 20 x ->exists b len,segments b len/\YB b len x) ->
Ycw segments records zones cell 8 ->
YeAh en(YiB cell(memory en cell)).
Proof.
intros Cat Al(Lo&Hi)K Fit Q Cell.
destruct(YeAm en hp tab segments records zones Cat)as(H&Name&Base&Ix&Bounds&Resident).
destruct(YeC6 _ _ _ _ _ cell Cell ltac:(unfold YB;lia))as(Covered&Away).
exists hp,tab,key,segments,(YKu records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p&n&Known&Range);specialize(Bounds p n Known);unfold YB in Range;lia.
Qed.
Theorem Yeai {F}(start en b u z:state 64 F)cell
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall x,Ycy key 20 x ->exists b len,segments b len/\YB b len x) ->
Ycw segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=YiB cell(memory u cell)).
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7P)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QEt.YPW)by(cbn[QEt.YPW map List.In]in*;tauto).
pose proof(Ye9J f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEn en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEo en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEp en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(Yeah u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->YeAh x frame)by(intros x Here;exact(YeEC cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE5 false)x ->YeAf x frame)by(intros x Here;apply YeAi;exact(YeEC cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeEK start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run cell eq_refl).
intros x Here;exact(YeEW cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End Qayo.

Module Qayp.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs.
Theorem Yeaj {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Ybo en YbN b ->
reached YbN b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
Y7 u bs tx msg fence first owns ->Yys u bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\
Ybe u h r/\Yj u tx 16=Word(Yx r)) ->
memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
destruct Cat as(h&seg&rec&zones&old&fresh&ix&Ptr&Dir&Block&Rows&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(_&_&Protected&_).
refine(Yeai start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia)_ Protected).
intros key K;destruct(Index key K)as(r&h& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybl u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yx q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya7 u h hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r In p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YB in*;lia].
Qed.
End Qayp.

Module QVK.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QcC Qn9 QpT Qnq Qmn QA2 Qlb Qzz QaQ QsC QatE Qdf Qe9 QkI Qem Qd7 QnQ QqK Qas.
Definition Yeak(segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b/\len=n).

Lemma Yeal {F}(s:state 64 F)hp tab size stride segments(records:word 64->Prop)b len:
w2n b+len<=w2n tab ->Yno s hp tab size stride segments(fun _ p=>records p) ->
Yno s hp tab size stride(Yeak segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,YdE s tab ks ns ord pos size stride cap ->
YvH segments tab stride ks ns ord cap ->YvH(Yeak segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T&NN&O) &K&KN&_);unfold YnB;repeat split;left;lia. }
destruct Old as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _(proj1(proj1 Ready))Apart)(conj Ready Rest))|].
destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x(or_introl Q)Cell).
Qed.

Theorem Yeam {F}(s:state 64 F)hp directory segments records zones floor b len:
YcM s hp directory segments records zones ->Yv1 directory records zones floor ->
88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->
let more:=Yeak segments b len in
YcM s hp directory more records zones/\Ycw more records zones b len.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)(Tab&Rs&Zs)Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(Yeal s hp directory 20 24 segments records b len ltac:(lia)Index)|].
refine(YeAo s s hp hp segments more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+intros ad R;right;specialize(Rs ad R);lia.
+intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End QVK.

Module QM0.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qdw Qb5 QaM Qev Qdq Qac QcD Qch Qbo Qay.
Local Definition Yean(p:prog 64):=match p with
|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "history_storage_address")
|_=>false end.
Local Definition Yeao:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route Yeao Yean YaV Ygr.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Y2I {F}(start s:state 64 F):
mapped start ->reached QG.entry_call start Ygr s ->
exists b ret,reached QG.entry_call start YaV b/\evaluate(Yj2,b)=(None,ret) /\
reached YaV b Ygr s/\Yl s=Yl ret/\clock s<=clock ret/\
FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(YeF _ _ _ _ _ _ history_invocation_parent(proj1 M)At)as(b&B&Path).
pose proof(YdO _ _ _ _ _ Path)as Whole.
destruct Path as(q&a& [= <-] &E1&q2&b0& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(Yj2,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(YC4,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached QG.entry_call start(Seq YC4 Yjl)b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq Ygr YhJ)c Ygr t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_&Eq)|(Bad&_)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](YNH[seq_first]Yean)YaV Yjl)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]YaV b Yjl c)by(exists YoU,a;split;[reflexivity|split;[exact E1|]];exists(Seq YC4 Yjl),b0;split;[reflexivity|split;[exact E2|]];exists Yjl,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(Yl6 _ _ _ _(strlit "pl")_ _ U eq_refl(proj1(path_mapped _ _ _ _ M B))Pre)as Pl.
pose proof(YB9(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))b0 _ _(proj1(path_mapped _ _ _ _ M AtC))Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(YAD _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End QM0.

Module QWe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS QVK Qem Qmt QkI Qdf QnQ QqK QaO Qaq Qe9 Qd7.
Lemma Yeap parts records zones prefix len b bytes:
Ycw parts records zones b bytes ->
Ycw(Yeak parts prefix len)records zones b bytes.
Proof.
intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma Yeaq {F}(s:state 64 F)hp tab parts records zones floor cell:
YcM s hp tab parts records zones ->Yv1 tab records zones floor ->
104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->
let more:=Yeak parts(n2w 88) (w2n cell+8-88)in
YcM s hp tab more records zones/\Ycw more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(Yeam s hp tab parts records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia)Limit)as(D&Cover).
set(more:=Yeak parts prefix len)in*.
assert(Cell:Ycw more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_&R&Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem Year {F}(s:state 64 F)bo arr pl rows n bs pivot cell:
YbP s bo arr pl rows n bs pivot ->
104<=w2n cell ->w2n cell+8<=w2n arr+128 ->
YbP s bo arr pl rows n bs cell.
Proof.
intros(Pay&Journal&Index&hp&tab&parts&records&zones&buf&floor&Dir&Views&Floor&Bound&Key&End&Block&_&Buf&Sk)Low High.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
set(more:=Yeak parts prefix len).
destruct(Yeaq s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D&Cell).
assert(V:Y2r s hp bs more records zones).
{ destruct Views as(B&Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply Yeap;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply Yeap;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(Yeap _ _ _ prefix len _ _ Block)(conj Cell(conj(Yeap _ _ _ prefix len _ _ Buf)(Yeap _ _ _ prefix len _ _ Sk)))).
Qed.

Import QM0 QbV Qdq.
End QWe.

Module Qayq.
Import Base Classical.
Import words.
Import panSem.
Import QWe QVK Qem QmQ Qj5 Qez Qyk QCE Qe9.
Open Scope N_scope.
Lemma Yeas parts records zones bs tx buf pivot cell:
let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=Yeak parts p n in
YRd parts records zones bs tx buf pivot ->Ycw more records zones cell 8 ->
YRd more records zones bs tx buf cell.
Proof.
intros p n more(B&T&_&Buf&Key)Cell;unfold YRd.
exact(conj(Yeap _ _ _ p n _ _ B)(conj(Yeap _ _ _ p n _ _ T)(conj Cell(conj(Yeap _ _ _ p n _ _ Buf)(Yeap _ _ _ p n _ _ Key))))).
Qed.
Theorem Yeat {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
Yys s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
104<=w2n cell ->w2n cell+8<=floor ->
Yys s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=Yeak parts p n).
destruct(Yeaq s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D&Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply Yeap;exact(Sep r Member q k Seg).
- intros q k Seg;apply Yeap;exact(SI q k Seg).
- exact(Yeas _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply Ywn;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End Qayq.

Module Qayr.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QarR QJc Ql0 QdA QaE4.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3R QRp Qac Qcj Qaul QN1 QhV Qaw9 QaI Qaud.
Theorem Y8M {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder msg fence first:
code initial=Yi ->reached QG.entry_call initial YdC x ->
List.In(f,body)YsO ->reached YdC x body u ->Ya u(strlit "addr")addr ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yam x bs pl rows n bo arr tx log builder msg fence first ->
exists hp r,Yo x hp/\Ybe x hp r/\Yj x tx 16=Word(Yx r) /\
Yau r=20/\Yb5 20(YZ r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(YeFR initial x u f body addr C Start Target At K)
as(item&finish&aw&i&value&Aw&T&I&Call&Frame).
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybl x tx _ _ spec Rows Member)as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yj x tx 16=Word(Yx r))in Field;change(Yau r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Frame).
pose proof(YeI6 x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Frame))as Classified.
assert(Name:aw=Yx r)by(pose proof(Captured aw Aw);congruence).
destruct(Ybkl item finish(Yx r)i _ _ ltac:(now rewrite<-Name)I Classified Call)as[Bad|(key&val&E&Fit&Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End Qayr.

Module Q1x.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs Qayp Qayq Qayr QN1 QhV.
Definition Yoa {F}(x u:state 64 F)tx:=
Yj u tx 16=Yj x tx 16/\forall aw,Yj x tx 16=Word aw ->
forall off,List.In off[0;8;32;40;48;80] ->Yj u aw off=Yj x aw off.
Lemma Yeau {F}(x u:state 64 F)bs tx msg fence first owns:
Y7 u bs tx msg fence first owns ->Yoa x u tx ->
forall h r,Yo x h ->Ybe x h r ->Yj x tx 16=Word(Yx r) ->Yau r=20 ->
exists top,Ybe u top r/\Yj u tx 16=Word(Yx r).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_) (Slot&Fields)h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybl u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yx q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:Yx q=Yx r)by congruence.
assert(D:YBH u(Yx r)=YBH x(Yx r)).
{ unfold YBH,YNP;repeat rewrite(Fields _ Aw)by(cbn;tauto);reflexivity. }
assert(q=r)by(rewrite<-(YqK u top q Q),Address,D;exact(YqK x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End Q1x.

Module Qays.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq.
Lemma Yeav parts records zones base len cell:
Ycw parts records zones base len ->YB base len cell ->
Ycw parts records zones cell 8.
Proof.
intros((q&cap&Known&Lower&Upper) &Recs&Lists)(L&H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold YU in*;lia.
Qed.
Definition Yeaw {F}(s:state 64 F)tx(cell:word 64):=
cell=(tx+n2w 16)%w \/exists aw off,Yj s tx 16=Word aw/\List.In off[0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma Yeax {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
Yys s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
Yeaw s tx cell ->
Yys s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Field.
destruct Regions as(Bs&Tx&Pivot&Buf&Key).
assert(Slot:forall b len off,Ycw parts records zones b len ->off+8<=len ->
Ycw parts records zones(b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(Yeav _ _ _ b len _ Protected).
destruct Protected as((q&cap&Known&L&E) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known)as(Q&Size&Top).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:Ycw parts records zones cell 8).
{ destruct Field as[->|(aw&off&Row&Off& ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybl s tx _ _ spec T Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj s tx 16=Word(Yx q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _(Sep q In _ _(or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End Qays.

Module Qayt.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM.
Theorem Yeay {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->reached YbN b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,Ycy key 20 a ->exists base len,parts base len/\YB base len a) ->
exists top more rs zs,w2n hp<=w2n top<=w2n Yz/\Yo4 hp parts records zones more rs zs/\
YcM z top dir more rs zs/\
forall base len a,Ycw parts records zones base len ->YB base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst YsO));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd Y0m).
{ change(List.In cmd(map snd YsO));apply in_map_iff;exists(f,cmd);auto. }
destruct(YeEr start en u z cmd hp dir parts records zones rv Body M Base Root(Yn _ _ _ _ _ _ Build At)
Dir Al(proj2 Bound)ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(Yeai start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand(Yeav parts records zones p len a Region Within)).
Qed.
End Qayt.

Module QPU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qje QdV QA2 Qem Qe9 Qaq QqK QauM Qdf Qad QaO QaH QQ QG Qco QJ Qaf QN QU Qhv QnQ Qayt Qb2 Q1x.
Open Scope N_scope.

Theorem Yeaz {F}(s t:state 64 F)hp top tab parts records zones packet bytes:
YcM s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
Yo t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yeo s hp tab parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
let more:=Ypf parts hp top in
YcM t top tab more records zones/\Ycw more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(Ypj s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow))Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_&_&_&Bounds&_&Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q&cap&Known&Lower&Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.

Lemma Yeb0 {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:
YcM s hp tab parts records zones ->Ycw parts records zones packet bytes ->
Yo4 hp parts records zones more rs zs ->YcM t top tab more rs zs ->
Ycw more rs zs packet bytes/\
forall b len,Yeo t top tab more rs zs b len ->YU b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q&cap&Q&L&U);destruct D as(_&_&_&B&_);specialize(B q cap Q).
pose proof(YW6 hp _ _ _ _ _ _ _ _ P ltac:(lia)Step)as Next.
split;[exact Next|];destruct Next as(Cover&Rows&Zones);destruct Final as(_&_&_&_&_&Cat).
exact(YBW t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End QPU.

Module QiC.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ.
Definition YTq {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes(extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAi ->Prop):Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
Yo s hp/\YcM s hp directory segments records zones/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
YcY s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)) ->YaB s hp r) /\
(forall r,List.In r(old++fresh) ->Yt2 segments records zones r) /\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\
Yau index=28/\w2n arr+128<=w2n(Yx index) /\YaB s hp index/\
Yav(YL8 bs tx(old++fresh))index/\Yav(fun b len=>b=buf/\len=64)index/\
Yt2 segments records zones index/\Yv1 directory records zones floor/\floor<=w2n hp/\
YRd segments records zones bs tx buf cell/\extra hp segments records zones/\
(forall b len,YZ index b len ->YU b len packet bytes).

Theorem Yeb1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAi ->Prop):
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall hp parts records zones old fresh,YcM s hp dir parts records zones ->
YRd parts records zones bs tx buf cell ->
List.Forall2(YaR s tx)tx_rows fresh ->
YcY s hp(Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yt2 parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top/\ Yo4 hp parts records zones more rs zs/\
YcM t top dir more rs zs/\
(forall base len a,Ycw parts records zones base len ->YB base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
YTq t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,Ycw parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycw parts records zones b len ->Ycw more rs zs b len).
{ intros b len R;exact(YW6 hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaB s hp r ->Yt2 parts records zones r ->YaB t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply YkD;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YeBi hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition Yl8 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=
YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun _ parts records zones=>Ycw parts records zones packet bytes).
Lemma Yeb2 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:
Yl8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover&Rows&Zones);destruct Dir as(_&_&_&_&_&Cat).
exact(YBW s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End QiC.

Module QRc.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.
Theorem Yzg {F}(s:state 64 F)bs tx msg fence first hp owns:
Y7 s bs tx msg fence first owns ->Yo s hp ->
exists old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\List.Forall2(YaR s msg)message_access_rows warm/\
YcY s hp owns((old++fresh)++warm) /\forall(t:state 64 F)stop,Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists old,fresh,warm;refine(conj Block(conj Tx(conj Warm(conj Gr _)))).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QRc.

Module Qty.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5 QlS.
Definition YAC {F}(s:state 64 F)hp parts records zones msg:=
Ycw parts records zones msg 176/\
exists warm,List.Forall2(YaR s msg)message_access_rows warm/\
forall r,List.In r warm ->Ybe s hp r/\Yt2 parts records zones r.

Lemma Yeb3 {F}(s:state 64 F)hp parts records zones msg:
YAC s hp parts records zones msg ->
forall warm,List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->
forall r,List.In r warm ->Yt2 parts records zones r.
Proof.
intros(_&ws&W&Group)warm B Ready r I.
assert(ws=warm)by(exact(Yhp s hp hp msg _ _ _ W B(fun r J=>proj1(Group r J))Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem Yeb4 {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
YcM s hp dir parts records zones ->Yo4 hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YAC s hp parts records zones msg ->
(forall b len a,Ycw parts records zones b len ->YB b len a ->memory t a=memory s a) ->
YAC t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Keep.
assert(Below:forall b len,Ycw parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycw parts records zones b len ->Ycw more rs zs b len).
{ intros b len R;exact(YW6 hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(fun b len a Seg=>Keep b len a(Sep b len Seg))).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qty.

Module Qayu.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QRc Qd5.
Theorem Yeb5 {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg
parts records zones old fresh:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YcY s hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yt2 parts records zones r) ->
Ycw parts records zones bs 80 ->Ycw parts records zones tx 72 ->
Ycw parts records zones msg 176 ->
(forall warm,List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe s hp r) ->
forall r,List.In r warm ->Yt2 parts records zones r) ->
(forall b len a,Ycw parts records zones b len ->YB b len a ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os&fs&ws&Block&Tr&W&Gr&Recover).
assert(Part:forall r,List.In r(os++fs) ->Ybe s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a[C|[C|[C|(r&b&len&I&Seg&C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot b len Seg).
Qed.
End Qayu.

Module Qayv.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qayu QkI Qbs QaA QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM QrW Qb1 Qa9 Qvp.
Theorem Yeb6 {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->reached YbN b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->
YcM u hp dir parts records zones ->sourceBase<=w2n hp ->
List.Forall2(YaR u bs)(block_rows++[YaF])old ->
List.Forall2(YaR u tx)tx_rows fresh ->YcY u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yt2 parts records zones r) ->
Ycw parts records zones bs 80 ->Ycw parts records zones tx 72 ->
Ycw parts records zones msg 176 ->
(forall warm,List.Forall2(YaR u msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybe u hp r) ->
forall r,List.In r warm ->Yt2 parts records zones r) ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\
forall a,Ycy key 20 a ->exists base len,parts base len/\YB base len a) ->
Y7 z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At))as Here.
pose proof(YP _ _(proj1 M)_ _ Here)as Code.
assert(Safe:YhI cmd=true/\keeps_key(strlit "bs")Ydj cmd=true/\keeps_key(strlit "ts")YAP cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure&Block&Tr).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&TxEnd&Fence&After&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(stop&more&rs&zs&Grow&Step&End&Keep).
assert(Range:Ygd u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(cmd,u)
Here Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
pose proof(proj1 End)as Final;unfold Yo in Final;rewrite Final in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yeb5 u z bs tx msg fence first hp stop owns reg parts records zones old fresh
Tables Ptr Final Align Grow(Yap _ _(proj1 block_pointer_after_init)(cmd,u)Code Block _ _ Run)
(Yap _ _(proj1 message_transaction_pointer)(cmd,u)Code Tr _ _ Run)Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End Qayv.

Module QeH.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=
Y7 s bs tx msg fence first owns/\YTq s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycw parts records zones packet bytes/\YAC s hp parts records zones msg).
Lemma Yeb7 {F}(u:state 64 F)tx hp old fresh reg parts records zones:
List.Forall2(YaR u tx)tx_rows fresh ->YcY u hp reg(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yt2 parts records zones r) ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\
Ybe u h r/\Yj u tx 16=Word(Yx r)) ->
forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\
forall a,Ycy key 20 a ->exists base len,parts base len/\YB base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r&h0& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybl u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yx q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya7 u h0 hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r Iq p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YB in*;lia].
Qed.
Theorem Yeb8 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->reached YbN b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\
Ybe u h r/\Yj u tx 16=Word(Yx r)) ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low(Tables&Cat)Index.
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
Yeb7 u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(Bs&Tr&_).
eapply Yeb6;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(Yeb3 _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yag false)YeEZ cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply Yeb1;[exact Cat|exact Dom|exact Byte|exact(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yeay start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(Yeb0 u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(Yeb4 u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
Theorem Yeb9 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
refine(Yeb8 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(Yeau x u bs tx msg fence first owns(proj1 Cat)Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
Qed.



Theorem YZQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Y7 s bs tx msg fence first owns/\Yys s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|apply Yeb2];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End QeH.

Module Q30.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS.
Theorem YebA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YB b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(Yzg s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yhp s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhp s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:Ycw parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcM t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Ypj s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YBW s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yda s hp index b k Ready S);lia. }
assert(HeatT:YAC t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(Yeb3 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yly s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkD;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Q30.

Module Qayw.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS Q30 QdI Q1x QgG Qa8 Qa9 Qayr.
Definition YebB {F}(s t:state 64 F)tx(row:record_table):=
Yj t tx(record_offset row)=Yj s tx(record_offset row) /\forall tab,Yj s tx(record_offset row)=Word tab ->
forall off,List.In off[0;8;32;40;48;80] ->Yj t tab off=Yj s tab off.

Lemma YebC {F}(s t:state 64 F)tx spec:Yl t=Yl s ->YebB s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>Yj z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>Yj z tab i)E)]. Qed.
Lemma YebD {F}(s u t:state 64 F)tx spec:
YebB s u tx spec ->YebB u t tx spec ->YebB s t tx spec.
Proof. intros(A&B)(C&D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma YMT spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma YebE {F}(s t:state 64 F)bs tx msg fence first owns p len spec:
List.In spec tx_rows ->
Y7 s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
YebB s t tx spec.
Proof.
intros Ms;pose proof(YMT spec Ms)as Fit;intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&_&Rows&_&Group&_)Own Size Low Write.
split;[unfold Yj;apply Write;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(Ybl s tx _ _ spec Rows Ms)as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yj s tx(record_offset spec)=Word(Yx q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YZ q(Yx q)88)by(left;auto).
pose proof(YcA s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yj;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End Qayw.

Module Qayx.
Import Base.
Import words.
Import panSem.
Import QaQ Qas Qbt QaH Qb1 Qaq Qa5 QZ QY Qad Qayw QaW Qac Qaf.
Open Scope N_scope.

Definition YebF {F}(ref s:state 64 F)tx spec p:=
Yj s tx(record_offset spec)=Word p/\
forall a,YB p 88 a ->memory s a=memory ref a.

Lemma YebG {F}(ref s t:state 64 F)tx spec p:
Yl t=Yl s ->YebF ref s tx spec p ->YebF ref t tx spec p.
Proof.
intros Same;change(YebF ref(Yl s)tx spec p ->YebF ref(Yl t)tx spec p);now rewrite Same.
Qed.

Lemma YebH {F}(ref s t:state 64 F)tx spec p:
List.In spec tx_rows ->w2n tx+72<=dimword 64 ->
(forall a,YB tx 72 a \/YB p 88 a ->memory t a=memory s a) ->
YebF ref s tx spec p ->YebF ref t tx spec p.
Proof.
intros Mem Bound Keep(Slot&Seen);split.
- unfold Yj in*;rewrite Keep;[exact Slot|left;unfold YB].
pose proof(YMT _ Mem);rewrite Yq by lia;lia.
- intros a C;rewrite(Keep a(or_intror C));exact(Seen a C).
Qed.

Lemma YebI {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word p ->
w2n tx+72<=w2n hp/\w2n p+88<=w2n hp.
Proof.
intros(h&os&fs&Ptr&_&_&_&TxFit&_&_&Bl&Tr&_&Gr&_)H Mem Slot.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact TxFit|].
destruct(Ybl s tx _ _ spec Tr Mem)as(xs&q&ys&Eq& (_&Q) &_).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L&_&Wide&Live).
exact(proj2(proj2(Yha s hp _ _ _ _ Live L Wide(Yx q)88(or_introl(conj eq_refl eq_refl))))).
Qed.
End Qayx.

Module Q6H.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcN Qts QaC QY QaH QaQ QaW Qb1 Qayx QZ Qad.
Import ListNotations.
Open Scope N_scope.

Definition YMi {F}(s:state 64 F)tx log address:=
w2n tx+72<=w2n address/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj s tx 32=Word address/\Yan s address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj s tx off=Word p/\Yd6 s p.

Theorem YebJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YMi s tx log address ->YMi t tx log address.
Proof.
intros Group Heap Dom Keep Keys(Addr&Before&Zero&Journal&Cap&Slot&Num&Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(YebI s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx&Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->Yj t b off=Yj s b off).
{ intros b off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _(conj _(conj _(conj _(conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p&P&Root).
assert(Binding:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|
exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec&InR&E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(YebI s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold Yd6 in*;rewrite Cell by lia;exact Root].
Qed.
End Q6H.

Module Qayy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbv QEg QuJ QmW Qi1 QdN QmI QrA QAW QYe Qi2 Qfk QaY QaN QaB Qfu Qam Qbi Qad Qbp QbR QjP QaV QaL QcK QPA QY QQb QU Qab QZ Qav Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qauq Qts Qah.
Local Example wrapper_result_rollback_globals:
forallb(fun k=>forallb(Qah.entry_ok k YdNi)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YebK {F}(s t:state 64 F)msg ptr packet:
code s=Yi ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybf s YkP post/\Yl post=Yl mid/\
Ya post(strlit "out")packet/\evaluate(YkP,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\
table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)
as(route&last&Path&Visit&Slots&E).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQC(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeFh route last packet msg(YP _ _ C _ _ Visit)Out Arg
(Yd0T route last msg ptr _ Arg Read Low E)E)
as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(YjO _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAJ s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YLG s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(Yn _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yo en stop)
by(change(Yo(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)
by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YAO key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbD _ _ _ _ Full).
- exact(QQb.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(Yn _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qayy.

Module Qayz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauq Qauu Qfk QaY QaL Qbv Qi1 Qar Qbp QcW QbG QacS QaA Qs7 Qtc QEY QbR QY QU Qac Qab QZ QQ QG Qaf QJ Q6H Qayy Qts.
Open Scope N_scope.

Theorem YebL {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaU s bs tx msg fence first owns ->
Yf7 s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YMi s tx log address ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YMi en tx log address/\
reached Ybf s Ych en/\evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
YaU en bs tx msg fence first(Yah owns packet stop) /\
Yf7 en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaU mid bs tx msg fence first(Yah owns packet stop) ->
Yf7 mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU t bs tx msg fence first(Yah owns packet stop) /\
Yf7 t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YebK s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room
&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yn8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeFf s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Yczv s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YebJ s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaU post bs tx msg fence first(Yah owns packet stop)).
{ change(YaU(Yl post)bs tx msg fence first(Yah owns packet stop));rewrite Post;exact Mt. }
pose proof(Yz5 mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeFr post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaU(Yl t)bs tx msg fence first(Yah owns packet stop));rewrite Final;exact Lt.
- exact(Yz5 last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qayz.

Module Qaz0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qci QcR Qts Qah QG QQ QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees(rounds:nat)(names:list funname):list funname:=
match rounds with
|O=>names
|S n=>expand_callees n(List.fold_left(fun seen f=>List.fold_left
(fun acc g=>if existsb(fun h=>bool_decide(h=g))acc then acc else g::acc)
(callees(Ynw f))seen)names names)
end.
Local Definition YebM:=Eval vm_compute in expand_callees 12[strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f))YebM.
Local Lemma YebN:
List.Forall(fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true/\
keeps_key k in_lookup(Yh guestFn_ext_code_of)=true)
[journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.

Theorem YebO {F}(s t:state 64 F)res key:
code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->
List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)YebN key InK)as(Entries&Body).
exact(Yap _ _ Entries(_,s)C Body _ _ E).
Qed.

Theorem YebP {F}(s t:state 64 F)res:
code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(YebO s t res journal_key C E(or_introl eq_refl)). Qed.
End Qaz0.

Module Qaz1.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.
Definition YebQ(p:prog 64):=negb(Ybee p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition YebR:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition YebS:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition YebT:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma YebU:forall p,List.In p(YeZ YebQ QG.entry_call) ->
p=YebR \/p=YebS \/p=YebT.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in(YeZ YebQ QG.entry_call)in exact xs) ->p=YebR \/p=YebS \/p=YebT).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition YebV(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=YbE.
Theorem YebW {F}(start:state 64 F):
code start=Yi ->YebV(globals start) ->
(forall s,reached QG.entry_call start YebS s ->YebV(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbE) ->
(forall s,reached QG.entry_call start YebT s ->YebV(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->
forall p s,reached QG.entry_call start p s ->YebV(globals s).
Proof.
intros C Init Inc Dec;apply(Ybeg[journal_key]YebV).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YebQ p=true)by(unfold YebQ;rewrite Simple,Keeps;reflexivity).
destruct(YebU p(Yc5 YebQ _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+rewrite evaluate_eqn in E;cbn[YebR evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+destruct(Inc s R Inv)as(n&N&Fit);rewrite evaluate_eqn in E;cbn[YebS evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(YbE)with 524288 in*;change(dimword 64)with 18446744073709551616;lia.
+destruct(Dec s R Inv)as(n&N&Pos);rewrite evaluate_eqn in E;cbn[YebT evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m&Q&Fit);rewrite N in Q;injection Q as<-;change(w2n n-1<=YbE);lia.
- exact Init.
Qed.
End Qaz1.

Module Qaz2.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.

Import Qjp Qaz1.
Definition cap_key:=strlit "journal_cap".
Definition YebX(p:prog 64):=negb(Ybee p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition YebY:prog 64:=Assign Global cap_key(Const(n2w YbE)).
Example capacity_writer:YeZ YebX QG.entry_call=[YebY].
Proof. vm_compute;reflexivity. Qed.
Definition YebZ(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=YbE.
Lemma Yeba {F}(start:state 64 F):
code start=Yi ->YebZ(globals start) ->
forall p s,reached QG.entry_call start p s ->YebZ(globals s).
Proof.
intros C Seed;apply(Ybeg[cap_key]YebZ).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YebX p=true)by(unfold YebX;rewrite Simple,Keeps;reflexivity).
pose proof(Yc5 YebX _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[YebY evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w YbE);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem Yebb {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
YebV(globals t) /\YebZ(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(Ybeb _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End Qaz2.

Module Qaz3.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ Qax6 QaR.

Import QDy QaW QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import Parameters.
Import QCF QayQ Qc1 Qaz2 QcK QG Qaw QaB Qa0 Qbo.
Definition Yebc {F}(p:prog 64):=forall(s t:state 64 F)rv,
evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma Yebd {F} p q:falls_through p=true ->@Yebc F q ->@Yebc F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(YaD p q s t rv Fall E)as(u&_&Run);exact(IH u t rv Run). Qed.
Lemma Yebe {F} x sh f es q:@Yebc F q ->@Yebc F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Rest& ->);exact(IH _ u rv Rest).
Qed.
Lemma Yebf {F}:@Yebc F(Yh guestFn_state_fresh_tx).
Proof.
unfold Yh;cbn[guestFn_state_fresh_tx body].
assert(End:@Yebc F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(YaD(Assign Global journal_key(Const(n2w 0)))_ st fin rv eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply Yebe|apply Yebd;[reflexivity|]].
Qed.

Lemma Yebg {F}(s t:state 64 F):code s=Yi ->
evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(Yc1 s t None _ _ Run)as(b&ls&rt&rv&fin&En&E&Frame&Loc).
destruct En as(vs&Args&L&Tick).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact(Yebf _ fin rv E).
Qed.
End Qaz3.

Module Qaz4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU QiL Qcw QaV Qac Qbo QgB Qa1 Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa QBS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YGZ bs pl rows count bo arr tx log buf cell directory floor).
Theorem Yebh {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeG2 x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(ObserveMark x y block Map(conj Tables Catalog)Addr Mark SeenX)). }
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y6J true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjD _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem Yebi input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->
active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(Yebh s t addr rv observe Frames ObserveMark
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7b input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,Yeo en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(YuU en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeF3 input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeF6 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qaz4.

Module Qaz5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBS Qs7 Qqd Qfd QDG Qau QbL QEZ Qez Qsr Qsd Qbp Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qaz4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YGZ bs pl rows count bo arr tx log buf cell directory floor).

Theorem Yebj input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site,Witness.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(Yebi bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Frames ObserveMark(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeFg start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
End Qaz5.

Module Qaz6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qaz5 QnS Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YGZ bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).

Theorem Yebk input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,Yl y=Yl x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->
evaluate(Y6J block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
(forall x y v,reached Yas out YrO x ->active_catalog x ->evaluate(YrO,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yebj bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrO,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeG9 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(ObserveCode code_entry post v(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjD _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End Qaz6.

Module Qaz7.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QiM.
Theorem Yebl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\
(forall peer p a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->p<>tab ->
YB p 88 a ->memory t a=memory s a) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(Yd0M s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczL s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(Ybl s tx _ _ peer Tx Mem)as(xs&q&ys&Eq& (_&Sl) &_).
change(Yj s tx(record_offset peer)=Word(Yx q))in Sl.
rewrite Sl in Cell;injection Cell as<-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite<-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yx q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qaz7.

Module Qaz8.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgG Qaz.
Import alignment.
Import Qaz7.
Lemma Yebm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
(forall peer p target a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->Yj s tx 40=Word target ->p<>target ->YB p 88 a ->memory t a=memory s a) /\
forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycy addr(record_key_size row)a ->exists b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(Yns addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yebl en fin bs pl rows n bo arr tx log builder false row(Yx item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peers&Words).
split;[change(YaZ(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(Yj s tx 40=Word(Yx item))in Field.
rewrite Field in Tar;injection Tar as<-.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(Yj(Yl en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qaz8.

Module Qaz9.
Import Base.
Import words.
Import panSem pan_commonProps.
Import Qb1 QaxV QaW Qbd Qbs QbQ QaH QY Qad QaQ Qas.
Open Scope N_scope.

Theorem Yebn {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:
YaZ s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->
Yj s tx(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Diff Slot Cell.
destruct(YDw _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YDw _ _ _ j b Tr B)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Theorem Yebo {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:
YaZ s bs pl rows n bo arr tx log builder ->
List.In a(block_rows++[YaF]) ->List.In b tx_rows ->
Yj s bs(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i&I);destruct(List.In_nth_error _ _ B)as(j&J).
destruct(YDw _ _ _ i a Bl I)as(u&U& (_&Su) &_).
destruct(YDw _ _ _ j b Tr J)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs&ys&Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2(map Yx xs)(map Yx(ys++fs))(Yx u)Unique).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End Qaz9.

Module QazA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau3 QgG Qaz8 Qb1 Qab QQ QN QT QJ Qaf Qad QY QZ QbQ QaW Qoh Qaq Qbc Qaz QaQ Qas Qaz9 Qayw QaxV Qbt.
Open Scope N_scope.

Theorem Yebp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:
let buf:=YE bs in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
List.nth_error tx_rows i=Some peer ->i<>4%nat ->
Yj s tx(record_offset peer)=Word p ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
forall a,YB tx 72 a \/YB p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(YMT _ Member)as Off.
destruct(YeDU s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data&_)|(u&mid&At&Key&Gl&Dom&Byte&Around&Write&Final&_)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Y4r s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h&old&fresh&_&_&_&_&TxFit&_&_&_&Tx&_&Gr&_).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(YDw _ _ _ 4%nat codeSpec Tx eq_refl)as(row&AtCode& (_&Mark) &_).
change(Yj s tx 40=Word(Yx row))in Mark.
pose proof(Yebn s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(YDw _ _ _ i peer Tx Ix)as(q&AtPeer& (_&Pq) &_).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:YZ q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ)buf 64 p 88(active_key_region bs pl rows n bo arr tx log builder)Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->Yj u tx off=Yj s tx off).
{ intros off H;unfold Yj;apply Around;right;rewrite Yq by lia;lia. }
pose proof(Yebm u mid bs pl rows n bo arr tx log builder Mu Gu
ltac:(fold buf;pose proof(w2n_lt tx);lia)Key Write)as(_&Peers&Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+rewrite(Records tx 72 a(or_intror(conj eq_refl eq_refl))Rec);apply Around;right;unfold YB in Rec;lia.
+rewrite(Peers peer p(Yx row)a Member(eq_trans(Cell _ Off)Slot) (eq_trans(Cell 40 ltac:(lia))Mark)Ne C).
apply Around;unfold YB in C;unfold YU in Apart;lia.
Qed.
End QazA.

Module QazB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qez QCQ QAa Qeb Qb1 QiM QaW Qbd QaQ Qbs Qar Qaz Qbb Qac Qay QQ QG QN QT QJ Qaf QY Qas Qbt Qcl QaH QU Qb2 Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QEZ Qaz7 Qaz9.
Theorem Yebq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf
(block:bool)addr i peer p:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some peer ->i<>0%nat ->Yj s tx(record_offset peer)=Word p ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y6J block,s)=(None,t) ->
YaZ t bs pl rows n bo arr tx log builder/\
(forall a,YB p 88 a ->memory t a=memory s a) /\
(forall b len a,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder M Group Ix Diff Peer Lo Near Addr Run.
set(row:=if block then YaF else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaF]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yx r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybl s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybl s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YDW kind)=Some(ValWord(Yx r))).
{ destruct block;cbn[kind base row]in*.
- exact(YBR s "bs" bs 72(Yx r)Bs Slot).
- exact(YBR s "ts" tx 8(Yx r)Ts Slot). }
change(evaluate(YDV kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YDW kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:Yj en base(record_offset row)=Word(Yx r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a In;rewrite Width in In.
refine(Yxr bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yx r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yebl en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Headers&Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>Yx r).
{ destruct block.
- intros E;apply(Yebo s bs pl rows n bo arr tx log builder row peer(Yx r)p Group Member InP(proj2 Slot)Peer);symmetry;exact E.
- exact(Yebn s bs pl rows n bo arr tx log builder i 0%nat peer row p(Yx r)Group Ix eq_refl Diff Peer(proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End QazB.

Module QazC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qaz5 QnS Qad Qaz6 Qayx QazA QazB QaQ Qas QaW QY Qaq Qa5 Qgg Qf7 Qae QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YGZ bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).

Theorem Yebr input ctxt s0 k out s t addr lower rv i spec p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
w2n bs<=w2n tx ->w2n bs<=w2n p ->Yj s tx(record_offset spec)=Word p ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YebF s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
refine(proj2(Yebk bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>YebF s x tx spec p)
D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(YebG s x y tx spec p Same).
- intros x y block Map(G&_)A E Seen.
destruct(Yebq x y bs pl rows count bo arr tx log buf block addr i spec p
Map G Ix Nr(proj1 Seen)Lo Near A E)as(_&Head&Record).
pose proof G as(h&os&fs&_&_&_&_&TxFit&_).
apply(YebH s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a[C|C];[exact(Record tx 72 a(or_intror(conj eq_refl eq_refl))C)|exact(Head a C)].
- intros x y hp(G&_)H Keep Seen.
destruct(YebI x bs pl rows count bo arr tx log builder hp spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YebH s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a[C|C];apply Keep;unfold YB in C;lia.
- intros x y val Here(G&_)E Seen.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))as Map.
destruct(Yo0 input ctxt s0 k out _ x D Out Here)as(owner&Bs&Sk).
pose proof G as(h&os&fs&_&_&_&_&TxFit&B&_);rewrite B in Bs;injection Bs as<-.
pose proof(Yva input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(YebH s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(Yebp x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia)ltac:(lia)Ix Nc(proj1 Seen)E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here(G&_)Ct E Seen.
pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
pose proof(Yn _ _ _ _ _ _ Out Visit)as Root.
destruct(YEf input ctxt s0 k out _ x D Out Visit)as(owner&nib&B&Nib&Nlo).
pose proof G as(h&os&fs&H&_&High&_&_&Bs&_);rewrite Bs in B;injection B as<-.
destruct(YebI x bs pl rows count bo arr tx log builder h spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YebH s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(YjQ x y a val(YP _ _(proj1 M)_ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a/\w2n a+8<=w2n h)by(destruct C as[C|C];unfold YB in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia)Nib ltac:(lia)ltac:(lia)U P E Ct).
Qed.
End ExternalCode.
End QazC.

Module QazD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGH QES Qu3 Qem Qhv Qca Qa9 Qbk Qby Qah QrW Qrr QAx Qkd QaT QBS Qs7 Qqd Qfd QDG Qau QEZ Qez Qsr Qsd Qd7 QdV Qdf Qar Qb1 Qh5 Qe9 Qaz QAa Qeb QCU Qcw QaV Qac Qbo QgB Quw QbV Qaj Qan QcB QBV QnR Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa Qaz5 QnS Qad Qaz6 Qayx QazA QazB QaQ Qas QaW QY Qaq Qa5 Qgg Qf7 Qae QZ QazC QdS Qd2 QcC QcN QaH Qdj QbA Qbb QbQ Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
YaZ s bs pl rows count bo arr tx log builder/\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YGZ bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YrO:= (Yh guestFn_get_code).

Theorem Yebs input ctxt s0 k out s t addr lower rv lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p/\Yj t tx(record_offset spec)=Word p/\Yd6 t p/\Yan t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(YcQw s tx lo hi tx_rows spec(List.nth_error_In _ _ Ix)Fresh)
as(p&stop&After& (Slot&Fit&keys&nodes&ord&half&Lay&_&Empty&_) &End).
destruct(Yebr bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P
Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot)Run Time)as(Found&Words).
assert(Word:forall off,off+8<=88 ->Yj t p off=Yj s p off).
{ intros off H;unfold Yj;apply Words;unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold Yd6 in*;rewrite Word by lia;exact Empty.
- destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&Zero) &_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End QazD.

Module QazE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QnS QBS Qcc Qez Qb1 Qar Qahk QF0 QiB Qc1 Qv2 Qfd Qaux Qauy Qa1 Qan QbV QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau Qrr Qa8 Qa9 Qcw QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YxU:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yla).

Import Qts Qaz0 Qaz3 Qah Qa9 QY QazD QayQ Qw2 QdS QcF Qd2 QaW QaC QeE Qbk QcN QaH QaQ QfC.
Theorem Yebt input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
w2n log+YJ<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p/\Yj ready tx(record_offset spec)=Word p/\ Yd6 ready p/\Yan ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yla ready/\
evaluate(Yla,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeFz start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&
Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YxU,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxU mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhE _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7h input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4s start sys target M Base At Origin)
as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeN _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo0 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yva input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YQ8 true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeGD start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(YaZ post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeGB bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out
(Yn _ _ _ _ _ _ Site Visit)
(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGE input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YebP ent post _(proj1 Mm)Call).
exact(Yebg sys mid(YP _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YQ8 true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YNr start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeYH start sys mid M Base FreshSite Fresh)
as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YebO ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(Yap _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbE))).
rewrite(YebO ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(Yebs bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGZ bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbnY mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(YGZ bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End QazE.

Module QazF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauz QnS Qcc Qez Qs7 Qb1 Qar QaA QCb QbR Qa8 Qrr QbV Qa9 QQd QKQ QOf QPd QbC QiB Qdn QaY Qbi QQb QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qtc QaH QY QahE Qdw Qbx QaiE QrN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Import Q90 QazE Qayx QaC Qts QcN QaW QaQ Qayw QZ Qaq.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 YF9 Yla)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yebu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj wrapper tx 32=Word address/\Yan wrapper address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p/\Yd6 wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yaj bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yf7 wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yebt input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready&extlast&tx&log&buf&directory&floor&LogOrder&Journal&Cap&Headers&Zero&JournalName&Ready&Ext&Exit&Cl&_&
Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7g YF9 Yla Yhe ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczO input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQb.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeFX ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeFf ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZP _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvH sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbE start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YHs _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p/\Yj wrapper tx(record_offset spec)=Word p/\Yd6 wrapper p/\Yan wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YebI ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in*;rewrite Keep;[exact Slot|pose proof(YMT spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yd6 in*;rewrite KeepField by lia;exact Root|split].
+rewrite Dom;exact(proj1 Count).
+rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QazF.

Module QazG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauw QcW QbG Q90 QYe Qcc Qez QaA Qb1 Qar Qpx QJ7 Qmb QBA Qa8 Qxz QbO Qdn Qbv QaL Qi1 Qe0 QcI Qfd Qbf Qan QbV Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbp QZ QbD QaV Qtc QaH QrN Q6H Qayz QazF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).

Theorem Yebv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YMi process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybf wrapper/\
evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybf wrapper Ych process/\
evaluate(Ych,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys Yfc before/\
evaluate(Yfc,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\
lower<=clock mid/\
Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YgX process msg te/\
Yaj bs tx/\w2n YG<=w2n bs/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YaZ process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfV process msg bs/\
Yf7 process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yan process msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
(exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\
exists stop,
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaU process bs tx msg fence first owns/\
(YaU mid bs tx msg fence first owns ->
Yf7 mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaU returned bs tx msg fence first owns/\
Yf7 returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Yebu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&
CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YH7 start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Y8s input ctxt s0 k call msg lower D Full U P Time Msg)
as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd7t input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeN _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Ye9 val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YebL wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yz5 call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)
as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y49 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBY wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YOx wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y0h wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YgX process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaO _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End QazG.

Module QazH.
Import Qbp Qad QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab Qav3 Q6H Qts.
Local Definition Yebw:=YeGM++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key Yebw=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbz Qac1 Qks Qac2 QaA QcA Qau Qnc Qkg Qav QA4 QjP Qfd Qary Qav2.
Lemma Yebx input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ych s ->Ya s(strlit "msg")msg ->YgX s msg te ->
YaZ s bs pl rows n bo arr tx log builder ->
YMi s tx log address ->evaluate(Ych,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ych s Yax after/\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YlX after frame/\
Yj after frame 112=panSem.Word msg/\YgX after msg te/\YaZ after bs pl rows n bo arr tx log builder/\exists hp,YMi after tx log address/\table_heap_frame s after hp hp/\(forall key,List.In key Yebw ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcV s bs pl rows n bo arr tx log builder msg fence first ->Ydc after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgF _ _ _ _ process_open_site _ _ _ _ _(reached_root Ych s)Run)as(b&z&Path&At&_&E).
destruct(Yrs _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(YjO _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YP _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y9X L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQF 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(YZU _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfs ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YA5 _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1p input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd3V s b msg Path Msg)as(Bm&Mem).
assert(Fb:YgX b msg te)by(unfold YgX,Yj in*;now rewrite Mem).
destruct(Yd3T input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YWn e mid _ Body)as Spent.
pose proof(Y3l start e(lower+1)M(Yae _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YGM e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&Hi&_).
pose proof(proj1(Ybpd e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ych s root_open b)in Steps.
assert(Keys:forall key,List.In key Yebw ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbG key _(Ybx key 10)Yfs Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YHs _ _ _ _ _ _ _(YP _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y49 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(YebJ s after bs pl rows n bo arr tx log builder hp address G H(table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd8R s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Yaa(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Yaa;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd8Q input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End QazH.

Module Q74.
Import Qbp Qad QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ych&&
call_global_check k(preserves_key k 10)Yfs.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbz Qac1 Qks Qac2 QaA QcA QjP Qfd QaB Qad Qb7 QgH Qch Qbp Qary Qav2 QaN Qsk Qbi QzS QqY.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=Ye7K s bs bo out tab/\YeGL s bs bo out tab.
End Q74.

Module QazI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2 Qbi.
Definition Ypk leaf allow:=YeR(fun q=>(arithmetic_read_only(arithmetic_reader 5)q||leaf q)%bool)(YEy allow).
Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->YdW root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcE root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma Yeby p:Ypk leaf allow p=true ->YdW root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdW root start Lift p).
{ refine(Yyl root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+apply(Same x t);[exact(Ydk _(YbQ 5)q Pure x t r(YP _ _(proj1 mapped_start)_ _ At)E)|exact L].
+assert(Px:P x)by(apply Get;[exact(YbD _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D&B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbQ 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QazI.

Module QazJ.
Import Qbp Qad QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QbD Qap QcI QCW Qdu Qi2 Qaf Qe3 QdQ Qaa Qaj Qai QbH QaL Qfa QjW Qfc Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qmb Qr6 QuJ QlR QaY Qdi QY Qb1 QgK QKQ Qa3 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ych&&
call_global_check k(preserves_key k 10)Yfs.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbz Qac1 Qks Qac2 QaA QcA QjP Qfd QaB Qad Qb7 QgH Qch Qbp Qary Qav2 QaN Qsk Qbi QzS QqY Q74 Qdk Qg7 Qbr Qat QbX QaE.
End QazJ.

Module QazK.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qara Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe Qary Qarz Qc6 Qgj QeP Qoh QcU QlC Qeq Qc8 Qbb Qav1 Q7P QrA Qab Qav QKQ Qbv QuJ Qfk QmI Qsk Qbi QjP Qaur QmW Qav2 QEg QcK Qfu Qi1 QaL Qbp Qb9 QavP QavQ QadK Qap QadM Q74 Qa3 QaF QaG QaK.
Import QazI Qce QazJ QAN Qf8 QUx QPY QlI Qbn Qbq Qbw ProtectedGlobal QaA Qah.
Definition Yebz(q:prog 64):=match q with Store a e=>YbRK a e|_=>false end.




Local Opaque YaI evaluate Yi.
End QazK.

Module QazL.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qara Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe Qary Qarz Qc6 Qgj QeP Qoh QcU QlC Qeq Qc8 Qbb Qav1 Q7P QrA Qab Qav QKQ Qbv QuJ Qfk QmI Qsk Qbi QjP Qaur QmW Qav2 QEg QcK Qfu Qi1 QaL Qb9 QavP QavQ QadK Qap QadM Q74 QaF QaG QaK QazI Qce QAN QUx QPY QlI Qbn Qbq Qbw QaA.
Import Qbu QQu Q3O QbU Qa3 ProtectedGlobal Qah Qbp.
Import Qf8 QbJ Qnk Qwe Qa9e QJ Qbg QcD QazJ QazK QiW QaAc Qa5u Qe3 Qdk QWn QaJ Qfc.
Lemma Yec0 {F}(s:state 64 F):reached Yax s preparation s.
Proof.
assert(Site:reached Yax s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End QazL.

Module QQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN QEE Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML.
Local Opaque Yi guestAst evaluate.
 
Theorem Yec1 {F}(s t:state 64 F)r hp key value ret:
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcZ(table_arrays_at r))(table_stride r)key(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP t stop r' /\
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YoS s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeKh s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(Yqr t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(YeZA t X r hp stop ns ord AX BX Grown).
Qed.
Import QOy QPg QH3 Qth Qag.
 
Theorem Yec2 {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YtQ s tx log ->mapped s ->Yo s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(exists top z fin,evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\
(forall outer,YaP s hp outer ->YkS s log(w2n nj)hp outer ->YkS z log(w2n nj+1)top outer) /\
Yxi s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\
code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,Yxi s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YtQ en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz&Vz)QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeXG s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YFw in Ev.
destruct(YaD(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeZo z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbC _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeYw in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in*.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YJ<=w2n tx)by exact After.
assert(OHen:YtQ en tx log).
{ refine(YeZk s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:Ya en(strlit "value")value)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeZm en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yxi s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yo en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yz).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(YeYx _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem Yec3 {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YtQ s tx log ->Yo s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,Yxi s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,Yo en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz) ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YtQ en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeZw root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as(top&z&fin&Site&Ev&Frame&_&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA).
apply(Yec2 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QQm.

Module QazM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
 
Definition Yec4 {F}(s:state 64 F)(bs tx msg log a:word 64):=
YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a \/
exists hp r b len,Yo s hp/\Ybe s hp r/\YZ r b len/\YB b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yec4 s bs tx msg log a ->memory t a=memory s a.










 


End Foot.
End QazM.

Module QOX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QazM QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
 
Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first kbuf:word 64)(r:table_instance):=
(exists hp old fresh warm L,Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yue s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)) \/
(exists hp off,Yo s hp/\List.In off[16;48;64] /\Yj s tx off=Word(Yx r) /\YaP s hp r) \/
(exists hp outer rws,YmG s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
 
Definition Yec5 {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first kbuf a:word 64):=
YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a \/
exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r/\YZ r b len/\YB b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma Yec6 r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YZ r b len ->YB b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Yec7 L:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Yue t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Yc0 s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(Yec6 r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:YcY t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(Yec6 r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc0 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yx7 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yx7 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yx7 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.






 


End WFoot.
End QOX.

Module QazN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QOX QazM QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
 
Definition Yec8 {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):=
(exists hp off,Yo s hp/\List.In off[16;48;64] /\Yj s tx off=Word(Yx r) /\YaP s hp r) \/
(exists hp outer rws,YmG s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,Yec8 s tx log kbuf r ->YZ r b len ->YB b len a ->memory t a=memory s a.








 




End AFoot.
End QazN.

Module QazO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt.

Import QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU QOC QAZ QaI.
Local Opaque Yi guestAst evaluate.
 
Theorem Yec9 {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Ygl en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yx q<>Yx m) ->
List.In r items ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YZ r c k ->YU b len c k) ->
YB b len x ->memory fin x=memory en x) ->
Yx r'=Yx r ->Yau r'=Yau r ->table_stride r'=table_stride r ->Ybe fin stop r' ->
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') ->
Yam fin bs pl rows n bo arr tx log builder msg fence first/\
Yue fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yx q=Yx r ->q=r).
{ intros q I E;exact(Ya7 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yx q=Yx r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yx q<>Yx r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YZ q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcA en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcY fin stop owns others).
{ apply(YkD en fin hp stop owns others(YwK en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:YcY fin stop owns(r'::others)).
{ apply(YeZI fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YZ q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YB bs 80 x \/YB tx 72 x \/YB msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YB b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YB in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaR fin bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaR fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaR fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeZO r r').
assert(UqO:forall q,List.In q old ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeZO;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeZO;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Ygl fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeZR en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(YeZQ fin bs r r' _ old Bo UqO Ea Eb Es)(YeZQ fin tx r r' _ fresh To UqF Ea Eb Es)(YeZQ fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YwK fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yx(rp x))Yx(fun q=>YeZP r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yc0 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybe fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yx7 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yx7 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yx7 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YwK fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeZP r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import Qxw QazN QOX Qaq Qas Qad Qd5 Qbj Qw2 QzD QrX QkU QaC.
 







 



 
Theorem YecA {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Ygl en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yx q<>Yx m) ->
List.In r items ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\Yx q<>Yx r/\YZ q b len) ->
YB b len x ->memory fin x=memory en x) ->
Yx r'=Yx r ->Yau r'=Yau r ->table_stride r'=table_stride r ->Ybe fin stop r' ->
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') ->
Yam fin bs pl rows n bo arr tx log builder msg fence first/\
Yue fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yx q=Yx r ->q=r).
{ intros q I E;exact(Ya7 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yx q=Yx r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yx q<>Yx r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YZ q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcA en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcY fin stop owns others).
{ apply(YkD en fin hp stop owns others(YwK en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:YcY fin stop owns(r'::others)).
{ apply(YeZI fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YZ q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YB bs 80 x \/YB tx 72 x \/YB msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YB in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaR fin bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaR fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaR fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeZO r r').
assert(UqO:forall q,List.In q old ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yx q=Yx r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeZO;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeZO;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Ygl fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeZR en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(YeZQ fin bs r r' _ old Bo UqO Ea Eb Es)(YeZQ fin tx r r' _ fresh To UqF Ea Eb Es)(YeZQ fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YwK fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yx(rp x))Yx(fun q=>YeZP r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yc0 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybe fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yx7 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yx7 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yx7 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YwK fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeZP r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End QazO.

Module QazP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QOi Qbb QaH QeP QjI QFX QK4 QFp QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QzD QHZ QNN QPf QHI QOx Ql2 QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy Qjh Qzu QNw QkU QOX QazM QQy Qxw QML QIE QiH QGp Qawd QHU Qaq Qth QZ Qbp Qd5 Qbj QazN.
Local Opaque Yi guestAst evaluate.
 
Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yx r) ->YaP s hp r ->
YZ r b len ->YB b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,Yf1 rws ptr<->Yf1 prior ptr) ->
Yx outer=address ->YmG s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
YZ r b len ->YB b len a ->memory t a=memory s a.






 


End AFoot3.
End QazP.

Module QazQ.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5.
Lemma YecB {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:
Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
forall tab key,Yv6 s tx(Yx outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)
(_&_&_&_&H&_&_&_& (R&_&Inner&_) &_)tab key Cases;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Cases as[(off&I&Slot)|[->|(src&I& <- &_)]].
- assert(Entry:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec&Isp& <-);destruct(YeLr s tx _ _ spec tab Tr Isp Slot)as(r&Ir& <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base&Width&Wide&Contents).
exact(proj2(proj2(YcA s hp _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl))))).
- exact(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(YiI s hp src _ _(proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End QazQ.

Module QazR.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.

Import Qjp Qaz1 Qaz2 Qaah QaxC QH3 QgO Qfd QlH Qbg QaxH Qax9 Qag Qab.
Definition YecC(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w YbE).




Definition YecD {F}(s:state 64 F):=
FLOOKUP(globals s)cap_key=Some(ValWord(n2w YbE)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbE.
Lemma YecE {F}(s u:state 64 F)(deleting:bool):code s=Yi ->YecC(globals s) ->
evaluate((if deleting then YeM4 else Qth.journal_guard),s)=(None,u) ->YecD s.
Proof.
intros C(cap&Cap&Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(YeM5 s u cap C Cap Run))|exact(proj2(Yd4H s u cap C Cap Run))]. }
destruct Live as(n&N&Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma YecF {F}(s t:state 64 F)rv:mapped s ->YecC(globals s) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return rv),t) ->YecD s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD Qth.journal_guard Y7o b last rv eq_refl Body)as(u&Guard&Tail).

assert(G:globals b=globals s)by(exact Gl).
unfold YecD;rewrite<-G;exact(YecE b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.

Lemma YecG {F}(s t:state 64 F)rv:mapped s ->YecC(globals s) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return rv),t) ->Yy t=Yy s \/YecD s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).

destruct(YeM9 _ _ b last rv Next Body)as[Same|(Visit&Work)].
- left;change(Yy(Yl t)=Yy s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(YaD YeM4 YeLz b last rv eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YecD;rewrite<-G;exact(YecE b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End QazR.

Module QazS.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QFk QJG QfV Qah.
Lemma YecH:
forallb(entry_ok(strlit "journal_n")YRG)(functions guestAst) &&
keeps_key(strlit "journal_n")YRG(YeIZ(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YecI {F}(s t:state 64 F)r value key target query val:
mapped s ->Ya s target(Yx r) ->Ya s query key ->Ya s val value ->
evaluate(YeKc target query val,s)=(None,t) ->
exists en fin rv,reached(YeKc target query val)s(Yh guestFn_jset)en/\Yl en=Yl s/\Yl t=Yl fin/\
Ya en(strlit "t")(Yx r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(Yc1 s t None _ _ Run)as(body&ls&rt&rv&fin&Entry&Body&Frame&_).
pose proof Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End QazS.

Module QazT.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Theorem YecJ {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:
Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->Yx fresh=hp ->
(forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off) ->
mapped en ->Yo en alloc ->w2n alloc<=w2n Yz ->w2n log+YJ<=w2n alloc ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->Ya en(strlit "t")(Yx outer) ->
88<=w2n log ->YAk(Yh guestFn_jset)en log ->
evaluate(Yh guestFn_jset,en)=(Some(panSem.Return ret),fin) ->
YkS fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun(tab key:word 64)=>tab<>hp).
assert(Good:A(Yx outer)alloc).
{ pose proof(YecB s bs tx hp log buf outer rows msg fence first owns Group Dir(Yx outer)alloc(or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in*;lia. }
assert(Past:Yss en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key&Saved&Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(YecB s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(YeMV en fin alloc log n(Yx outer)ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top&z&Site&Hp&Grow&Al&After).
intros i Lt E;destruct(After i Lt)as(a&k&v&Tab&_&_&Distinct);rewrite E in Tab;injection Tab as<-;exact(False_rect _(Distinct Id)).
Qed.
End QazT.

Module QazU.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ QaK QAE Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.

Import Qjp Qaz1 Qaz2 Qaah QaxC QH3 QgO Qfd QlH Qbg QaxH Qax9 Qag Qab.

Import Qad Qae QazR Qat QaE.




Definition append_tail(deleting:bool):prog 64:=match(if deleting then YKV else YFw)with Seq _ tail=>tail|_=>Skip end.
Lemma YecK {F}(s t:state 64 F)(deleting:bool)rv n:
code s=Yi ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate((if deleting then YKV else YFw),s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then YKV else YFw)=Seq YebS(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(YaD YebS(append_tail deleting)s t rv eq_refl E)as(u&Inc&Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[YebS evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _(@YvW F journal_key 16)_ Q(set_global journal_key(ValWord(n+n2w 1)%w)s)t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QazU.

Module QazV.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX.
Theorem YecL {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->YmG s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
exists en fin top rv,
mapped en/\reached Ypo s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\
Yo en top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbE/\
Ya en(strlit "t")(Yx outer) /\Ya en(strlit "key")addr/\Ya en(strlit "value")hp/\
YAk(Yh guestFn_jset)en log/\memaddrs en=memaddrs s/\be en=be s/\
(forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
destruct(YecI mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Ypo s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YAk(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YecH as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YecF en fin rv Me ltac:(exists(n2w YbE);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _(conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(Yl en)=memaddrs s/\be(Yl en)=be s/\forall x,w2n x+8<=w2n hp ->memory(Yl en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End QazV.

Module QazW.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp.

Import Qaah QaxF.
Lemma YecM {F} root(start s t:state 64 F)hp log n outer x y ret:
YaP s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbE ->w2n log+YJ<=dimword 64 ->
Ya s(strlit "t")(Yx outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y7o s ->evaluate(Y7o,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=Yab hp(n2w(Yau outer))in reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQA s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yx outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd4K root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yau outer)by exact(YeMJ s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma YecN {F} root(start s t:state 64 F)hp log outer ret:
YaP s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx outer) ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin n,let next:=Yab hp(n2w(Yau outer))in reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbE/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s/\be z=be s/\YQA s z hp next log/\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=Yx outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem D0 B0 Row)).
destruct(YecM root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QazW.

Module QazX.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QlH QAE Qth QaD Qfd Qgv Qo0 Qaaf Qad QiZ QdI Qbc Qaac.

Import QgO Qaag QbD Qaah Qdb.
Import alignment.
Import QiX Qcp Qae QazW QtN Qas QiH.
Theorem YecO {F} root(start s t:state 64 F)hp log outer key val ret:
YaP s hp outer ->let tab:=Yx outer in
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv n,let next:=Yab hp(n2w(Yau outer))in reached root start(Yh guestFn_htab_set)en/\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbE/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\YQA s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YecN root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)
as(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaD journal_increment(Seq Yd4b(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd4b u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yd4b _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QazX.

Module QazY.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF QaxL QaxI QaxE.
Theorem YecP {F} root(start s t:state 64 F)hp log n ret outer:
let tab:=Yx outer in
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaP s hp outer ->aligned 3 hp ->
YkS s log(w2n n)hp outer ->88<=w2n log ->YAk root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YkS t log(w2n n+1)(Yab hp(n2w(Yau outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YkS b log(w2n n)hp outer).
{ unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem Dom Byte Row)).
destruct(YeMK root start b last false YFw hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Bsize:w2n bytes=Yau outer)by exact(YeMJ b hp outer bytes Rb Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeMR root start z fin t YFw log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End QazY.

Module QazZ.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QazX QazY QaxI QaxP QGp QHU.
Theorem YecQ {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->
Yau src=32 ->Yhc s(Yx outer)bits(Yf1 prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
YkS s log(w2n n)hp outer ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior) /\YkS t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YecO _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeKa en fin next outer src prior key rv(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow)Q Me Te Ke Ve W(YWo s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop&r&Choice&Ready&Own&Index).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top/\Yx r=Yx outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(Yh3 fin t top r Frame);exact(YqI fin stop top r Ready(proj1 Order))|].
split;[change(Yhc(Yl t)(Yx r)bits(Yf1(src::prior)));rewrite Frame;exact Own|].
split;[change(YUD(Yl t)r(src::prior));rewrite Frame;exact Index|].
pose proof(YecP _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YeMY next outer top r).
{ destruct Form as[(-> &_)|(ns&ord& -> &_)].
- unfold YeMY;repeat split;intros;auto;lia.
- apply(YeMa fin next outer top ns ord(YqI fin stop top _ Ready(proj1 Order)));lia. }
apply(YKZ t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeMZ next outer top r k Line)|exact Keys].
Qed.
End QazZ.

Module Qaza.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV QazZ QapG QIw QHU.
Theorem YecR {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->YmG s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(YcZ(table_arrays_at outer))(table_stride outer)addr(Yau outer)) ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
YkS s log(w2n n)hp outer ->
forall next row fresh,Yo t next ->YaP t next row ->Yx row=Yx outer ->Yx fresh=hp ->Yau fresh=32 ->
YkS t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(YecL s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YZ outer b len ->YB b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(YiI s hp outer _ _ R S);unfold YB in Cell;lia. }
assert(Re:YaP en top outer)by(exact(YqI en hp top outer(Yep s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:YkS en log(w2n n)top outer).
{ apply(YKZ s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(Y7p hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yj;apply Old;destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(YcZ(table_arrays_at outer))(table_stride outer)addr(Yau outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold Yd6,Yj in*;rewrite(Seg(Yx outer)88);[exact Z|left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated&Fit' &Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YecQ en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap
(YIx s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW
(YWo s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)
as(q&target&Ptr&_&_&Id2&Shape&_&_&Keys).
assert(E:Yo fin next)by(change(Yo(Yl fin)next);rewrite<-Exit;exact Nt).
unfold Yo in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
assert(Ident:target=row)by(exact(Y5U t next next target row(proj1(Yh3 fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(YkS(Yl t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qaza.

Module Qazb.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah.
Theorem YecS {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
forall fresh next,Yx fresh=hp ->YkS t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run fresh next Id.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
destruct(YecI mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Ypo s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YAk(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YecH as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YecF en fin rv Me ltac:(exists(n2w YbE);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
change(YkS(Yl t)log(w2n n+1)next fresh);rewrite Exit.
apply(YecJ s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold Yj;change(memory(Yl en)(YgQ log i+n2w off)%w=memory s(YgQ log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(Yo(Yl en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End Qazb.

Module Qazc.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah Qazb.
Theorem YecT {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
YV7 s tx log(w2n n)hp rows ->forall fresh next,Yx fresh=hp ->w2n hp<=w2n next ->YV7 t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r[<-|I].
- split.
+destruct Group as(h&_&_&_&P&_&_&_&Tx&Fence&Msg&Bound&_);pose proof Dir as(_&_&_&_&Hp&_);unfold Yo in Hp,P;rewrite Hp in P;injection P as<-;rewrite Id;lia.
+exact(YecS s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order&Keys);split;[exact Order|];destruct Updates as(Sets&Dels).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
destruct(YecI mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Ypo s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YAk(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YecH as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YecF en fin rv Me ltac:(exists(n2w YbE);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Inner&_) &_).
destruct(Inner r I)as(_&_&_&Apart).
assert(Dist:Yx outer<>Yx r).
{ intro E;destruct(Apart _ _ _ _(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun(tab k:word 64)=>tab=Yx r ->YXs next r k).
assert(Past:Yss en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YgQ log i+n2w off)%w=memory s(YgQ log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk&Eq&Region);rewrite Key' in Eq;injection Eq as<-.
destruct Region as(z&B&C' &W&Z&Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
destruct(YeMV en fin top log n(Yx outer)rv A Me He ltac:(lia)ltac:(lia)
ltac:(rewrite Ge,G by(cbn;tauto);exact J)C N Target ltac:(intro E;contradiction)Past Low U Body)as(_&_&_&_&_&_&After).
change(YkS(Yl t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a&k&v&Tab&Key' &_&Region).
change(Yj fin(YgQ log i)0=Word(Yx r))in Target';rewrite Target' in Tab;injection Tab as<-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qazc.

Module Qazd.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX.
Theorem YecU {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\
Yss t log(w2n n+1)(Yv6 s tx(Yx outer)rows).
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)
as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YQ _ _ _ _ Alloc M)as Mm.
destruct(YecI mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm
ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)
as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Ypo s(Yh guestFn_jset)en).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YAk(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply Yn;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YecH as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YecF en fin rv Me ltac:(exists(n2w YbE);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yo en top)by(change(Yo(Yl en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(Yd4a _ _ en fin top log(Yx outer)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Target(reached_root _ _)Body)
as(z&last&next&len&R&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YecK z last false rv n(YP _ _(proj1 Me)_ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:Yss en log(w2n n)(Yv6 s tx(Yx outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YgQ log i+n2w off)%w=memory s(YgQ log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;auto. }
destruct(YeMV en fin top log n(Yx outer)rv(Yv6 s tx(Yx outer)rows)Me He ltac:(lia)ltac:(lia)Je C N Target(or_intror(or_introl eq_refl))Past Low U Body)as(_&_&_&_&_&_&Out).
change(Yss(Yl t)log(w2n n+1)(Yv6 s tx(Yx outer)rows));rewrite Exit;exact Out.
Qed.
End Qazd.

Module Qaze.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV.
Theorem YecV {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->YmG s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
Yxu s log(w2n n)outer rows ->
forall row fresh,Yx row=Yx outer ->
Yxu t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(YecL s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YZ outer b len ->YB b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(YiI s hp outer _ _ R S);unfold YB in Cell;lia. }
assert(Pre:Yxu en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off).
{ intros off Size;unfold Yj;apply Old.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _)by lia;exact(Past i Lt). }
pose proof(YeMN en fin top log n(Yx outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key
(YqI en hp top outer(Yep s en hp outer R Dom Byte Seg)ltac:(lia))
(YWo s en hp outer _ _ R Dom Seg Owned)Pre Low Updates Ev)as Done.
change(Yxu(Yl t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(YeJh fin log(w2n n+1)outer rows row(fresh::rows)Done Id).
intros ptr(r&I&E&W);exists r;split;[right;exact I|auto].
Qed.
End Qaze.

Module Qazf.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk Qawl QapG Qaww Qawm.
Theorem YecW {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yx src) ->
YaP s hp src ->Yd6 s(Yx src) ->Yav(YZ src)outer ->
Yav(fun b n=>b=log/\n=YJ)src ->w2n log+YJ<=w2n hp ->
Yau src=32 ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(YeIm,s)=(None,t) ->
exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior) /\
Yau row=Yau outer/\YaP t top src/\Yd6 t(Yx src) /\
Yav(fun b n=>b=log/\n=YJ)row/\Yav(YZ row)src/\
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)outer ->YaP t top peer/\Yav(YZ peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeKd s t outer(Yx src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q];[left;change(Yd6(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeL9 s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top&row&P&A&Size&Id&R&O&I&Width&Src&Z&Out&Pair).
destruct(YeKl en fin hp log outer key(Yx src)rv(Yh3 s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop&target&Hp&_&_&Id2&_&Shape&Peers).
assert(Frame:Yl fin=Yl t)by exact(eq_sym Exit).
assert(Top:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Hp).
unfold Yo in Top,P;rewrite P in Top;injection Top as<-.
assert(Eq:target=row)by exact(Y5U t top top target row(proj1(Yh3 fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(Yh3 s en hp peer Entry Before)Away Disj)as(Done&Sep).
exact(conj(Yh3 fin t top peer Exit Done)Sep).
Qed.
End Qazf.

Module Qazg.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk QJG Qawv QMw Qaww QeE Qah Qa9 Qazf.
Theorem YecX {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->YcY s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
owns log YJ ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->
Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(Ypo,s)=(None,t) ->
exists top row src,Yx src=hp/\Yau src=32/\Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf1(src::prior)) /\YUD t row(src::prior) /\Yau row=Yau outer/\YaP t top src/\Yd6 t(Yx src) /\
Yav(fun b n=>b=log/\n=YJ)row/\Yav(fun b n=>b=log/\n=YJ)src/\Yav(YZ row)src/\
Ya t(strlit "inner")(Yx src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)outer ->YaP t top peer/\Yav(YZ peer)row/\Yav(YZ peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YZ outer b n ->YB b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(YiI s hp outer b n Row Seg);unfold YB in Cell;lia. }
assert(Q:Yd6 mid(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Z|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yav(fun b n=>b=log/\n=YJ)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yav(fun b n=>b=log/\n=YJ)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yan mid(Yx src)24(n2w 0))by(rewrite Addr;exact(YeKo s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeL8 mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yav(YZ src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YecW mid t next log outer src prior key
(YqI mid hp next outer(Yep s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(YWo s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair&Remain).
destruct(Yc1 mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaP mid next peer).
{ apply(YqI mid hp next peer);[|lia];apply(Yep s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(YiI s hp peer b n Before Seg);unfold YB in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End&SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(YiI s hp peer b n Before Bs).
pose proof(Yda mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qazg.

Module Qazh.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk Qawl QapG Qaww Qawm Qawn.
Theorem YecY {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun c len=>c=log/\len=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yx outer) ->YU b n log YJ ->
evaluate(YeIm,s)=(None,t) ->forall x,YB b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YeKd s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)
as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q];[left;change(Yd6(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeKk en fin hp log outer key ptr rv(Yh3 s en hp outer Entry Row)
ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)
as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeKm s hp outer b n Row Older)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qazh.

Module Qazi.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qawu QFk QJG Qawv QMw Qaww QeE Qah Qa9 Qazh.
Theorem YecZ {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->YcY s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
owns log YJ ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->
88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yx outer) ->YU b n log YJ ->
evaluate(Ypo,s)=(None,t) ->forall x,YB b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Ypo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIn,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeIa s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YZ outer b n ->YB b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(YiI s hp outer base len Row Seg);unfold YB in Cell;lia. }
assert(Q:Yd6 mid(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Z|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yav(fun b n=>b=log/\n=YJ)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(YecY mid t next log outer hp key b n
(YqI mid hp next outer(Yep s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)
ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YB in Cell;lia.
Qed.
End Qazi.

Module Qu1.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR.
Theorem YFz {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem Yeca {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
apply Write;lia. }
assert(Parts:forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(YuU s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ync s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yda s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFW s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qu1.

Module Qazj.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE.
Theorem Yecb {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
Yxu s log(w2n n)outer rows ->YkS s log(w2n n)hp outer ->YV7 s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yx outer) ->YU tx 72 log YJ ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->YLR s hp outer addr ->
YAk Ypo s log ->evaluate(Ypo,s)=(None,t) ->
exists fresh,Yx fresh=hp/\Yau fresh=32/\Ya t(strlit "inner")hp/\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\
YOl t tx hp log buf(Yx outer)(fresh::rows)(w2n n+1) /\
Yss t log(w2n n+1)(Yv6 t tx(Yx outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&_);pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YIx s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:YcY s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YecX s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)
as(top&row&src&Addr&Width&Pt&A&Grow&Id&R&O&I&W&Linked&Empty&Out&Inside&Sep&Name&Locals&Rest).
assert(Keep:forall x,YB tx 72 x ->memory t x=memory s x).
{ exact(YecZ s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)
Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (Ypo,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (Ypo,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (Ypo,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:YmG t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YeLI s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(YecU s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt&Room&Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite<-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+exact(YecV s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+exact(YecR s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+exact(YecT s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix&Sl)|[E|(r&Ir&Eq&Size)]].
+left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+right;left;exact E.
+right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qazj.

Module Qazk.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QaWQ QaNm QFk Qdd QaK QaB Qaw QGV QazS.
Lemma Yecc {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached YHt s YeKe en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\memaddrs en=memaddrs s/\be en=be s/\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeKe,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M H Fit Run;unfold YHt in Run.
destruct(YQ1 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdT entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yo s p)in P;unfold Yo in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaD value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaD YeKe _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybj _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YQ _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(YrW b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem Yecd {F}(s t:state 64 F)hp row key ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "inner")(Yx row) ->Ya s(strlit "key")key ->
evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached YHt s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin/\mapped en/\Ya en(strlit "t")(Yx row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\
globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(Yecc s t hp ret M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(YecI u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(Qaa.Yn _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yl en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yl en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qazk.

Module Qazl.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QFp QazX QazY QaxI QaxP QGp QHU.
Theorem Yece {F}(s t:state 64 F)hp log outer key value n ret:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
YkS s log(w2n n)hp outer ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,Yo t top/\aligned 3 top/\w2n(Yab hp(n2w(Yau outer)))<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\YkS t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YecO _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yd6 en(Yx outer) \/YoP(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd6,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaP en next outer)by exact(YqI en hp next outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YGk(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYn en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,YeMY next outer top r/\YaP fin top r).
{ assert(Same:YeMY next outer top outer)by(unfold YeMY;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(YqI fin next top outer);[exact(proj2(Yd65 en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(YeKh en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj Same(YqI fin next top outer Keep More)).
+unfold Yo in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj(YeMa fin next outer top ns ord Moved More)Moved). }
destruct After as(r&Line&Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(Yo(Yl t)top);rewrite Frame;exact Pt|fold next;lia|exact(Yh3 fin t top r Frame Ready)|].
pose proof(YecP _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.

apply(YKZ t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeMZ next outer top r k Line)|exact Keys].
Qed.
End Qazl.

Module Qazm.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF QaxL QaxI QaxE.
Theorem Yecf {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=Yx target in
YaP s hp target ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaP s hp outer ->aligned 3 hp ->
YkS s log(w2n n)hp outer ->88<=w2n log ->YAk root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YkS t log(w2n n+1)(Yab hp(n2w(Yau target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YkS b log(w2n n)hp outer).
{ unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem Dom Byte Row)).
destruct(YeMK root start b last false YFw hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(TargetB:YaP b hp target)by exact(YhG s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=Yau target)by exact(YeMJ b hp target bytes TargetB Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeMR root start z fin t YFw log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qazm.

Module Qazn.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab QFp QazX QazY QaxI QaxP QGp QHU Qazl Qazm QCF QzD QapG.
Theorem Yecg {F}(s t:state 64 F)hp log outer key value n ret tx rows:
let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->
(Yd6 s(Yx outer) \/YoP(Yx outer)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride outer)key(Yau outer)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
List.In outer rows ->(forall r,List.In r rows ->YaP s hp r) ->YV7 s tx log(w2n n)hp rows ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall top row,Yo t top ->YaP t top row ->Yx row=Yx outer ->
YV7 t tx log(w2n n+1)top(row::YeLD row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order&Keys).
destruct(Yece s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)
as(stop&target&P&A&Grow&Target&R&Done).
unfold Yo in Pt,P;rewrite Pt in P;injection P as<-.
assert(Eq:target=row)by(exact(Y5U t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q[<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply YeLE in Other as(In&Diff);destruct(Hist q In)as(OldOrder&OldKeys);split;[exact OldOrder|].
pose proof(Yecf _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T(Ready q In)Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(YKZ t t log(w2n n+1)(w2n n+1)(Yab hp(n2w(Yau outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y7p _ q k top Reg);lia|exact Peer].
Qed.
End Qazn.

Module Qazo.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE QGV Qazk Qazn Qazl Qazm QapG.
Theorem Yech {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->YmG s tx hp log buf outer rows ->List.In src rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbE ->88<=w2n log ->
Ya s(strlit "inner")(Yx src) ->Ya s(strlit "key")addr ->YLR s hp src addr ->
YAk YHt s log ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
YkS s log(w2n n)hp outer ->YV7 s tx log(w2n n)hp rows ->
forall top row,Yo t top ->YaP t top row ->Yx row=Yx src ->
YkS t log(w2n n+1)top outer/\YV7 t tx log(w2n n+1)top(row::YeLD row rows).
Proof.
intros M Dir Ix Count Room Low T K Q(Sets&Dels)Run Outer Prior top row Pt Rt Id.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&Rows&_) &_).
destruct(Yecd s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*;pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,YaP s hp r ->YaP en h r).
{ intros r Row;apply(YqI en hp h r);[apply(Yep s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(YiI s hp r b len Row Seg);unfold YB in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,YkS s log(w2n n)hp r ->YkS en log(w2n n)h r).
{ intros r Past;apply(YKZ s en log(w2n n)(w2n n)hp h r r(N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(Y7p hp r k h Reg);lia|exact Past]. }
assert(U:YAk(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply Yn;eassumption).
destruct(Rows src Ix)as(Src&_&Log&_);assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:YLR en h src addr).
{ destruct Q as[Z|(Alloc&F' &Sep)];[left|right].
- unfold Yd6,Yj in*;rewrite Old;[exact Z|].
pose proof(YiI s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:Yo fin top)by(change(Yo(Yl fin)top);rewrite<-Exit;exact Pt).
assert(Rf:YaP fin top row)by(exact(Yh3 t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,Yab;apply aligned_align).
destruct(Prior src Ix)as(_&OldSrc).
destruct(Yece en fin h log src addr hp n rv(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C
(YIx s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N(Move src OldSrc)U Ev)as(stop&updated&Hs&_&More&_).
unfold Yo in Hs;rewrite P in Hs;injection Hs as<-.
change(YkS(Yl t)log(w2n n+1)top outer/\YV7(Yl t)tx log(w2n n+1)top(row::YeLD row rows));rewrite Exit;split.
- pose proof(Yecf _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia)Je C N Tab(Ready outer R)A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(YKZ fin fin log(w2n n+1)(w2n n+1)(Yab h(n2w(Yau src)))top outer outer(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y7p _ outer k top Reg);lia|exact Other].
- refine(Yecg en fin h log src addr hp n rv tx rows(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C
(YIx s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+intros q I;exact(Ready q(proj1(Rows q I))).
+intros q I;destruct(Prior q I)as(OldOrder&Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qazo.

Module Qazp.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV QGV Qazk Qawr.
Theorem Yeci {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->YmG s tx hp log buf outer rows ->List.In src rows ->Yau src=32 ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
Ya s(strlit "inner")(Yx src) ->Ya s(strlit "key")addr ->
YAk YHt s log ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
Yxu s log(w2n n)outer rows ->Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\
Yxu t log(w2n n+1)outer rows/\Yss t log(w2n n+1)(Yv6 s tx(Yx outer)rows).
Proof.
intros M Dir Ix Width Count Low T K(Sets&Dels)Run Past Hist.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&_) &Owned).
destruct(Yecd s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*;pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:YAk(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply Yn;eassumption).
destruct(YecF en fin rv Me ltac:(exists(n2w YbE);split;[exact C|right;reflexivity])Ev)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(Yd4a _ _ en fin h log(Yx src)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Tab(reached_root _ _)Ev)
as(z&last&next&len&Rz&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YecK z last false rv n(YP _ _(proj1 Me)_ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+assert(Seg:forall b len a,YZ outer b len ->YB b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(YiI s hp outer _ _ R S);unfold YB in Cell;lia. }
assert(Pre:Yxu en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _)by lia;exact(Past i Lt)).
change(Yxu(Yl t)log(w2n n+1)outer rows);rewrite Exit.
exact(YeMN en fin h log n(Yx src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key
(YqI en hp h outer(Yep s en hp outer R Dom Byte Seg)ltac:(lia))
(YWo s en hp outer _ _ R Dom Seg Owned)Pre Low U Ev).
+set(A:=Yv6 s tx(Yx outer)rows).
assert(Pre:Yss en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab' &Key' &Saved&Allowed);exists a,k,v;rewrite !(Keep _)by lia;auto).
assert(Good:A(Yx src)h)by(right;right;exists src;auto).
destruct(YeMV en fin h log n(Yx src)rv A Me He ltac:(lia)ltac:(lia)Je C N Tab Good Pre Low U Ev)as(_&_&_&_&_&_&Done).
change(Yss(Yl t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qazp.

Module Qazq.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib QaS Qab Qyw QlS QGV QFk Qawi Qawk Qawm QapG.
Theorem Yecj {F}(s t:state 64 F)hp log outer inner pre post key ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->YaP s hp inner ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->Yav(fun b n=>b=log/\n=YJ)inner ->
Yav(YZ outer)inner ->mapped s ->Ya s(strlit "inner")(Yx inner) ->Ya s(strlit "key")key ->
(Yd6 s(Yx inner) \/YoP(Yx inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcZ(table_arrays_at inner))(table_stride inner)key(Yau inner)) ->
Yhc s(Yx outer)bits(Yf1(List.app pre(inner::post))) ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
exists top updated,Yo t top/\aligned 3 top/\w2n hp+32<=w2n top<=w2n Yz/\YaP t top outer/\
Yx updated=Yx inner/\Yau updated=Yau inner/\YaP t top updated/\
Yhc t(Yx outer)bits(Yf1(List.app pre(updated::post))) /\YUD t outer(List.app pre(updated::post)) /\
(forall peer,YaP s hp peer ->Yav(fun b n=>b=log/\n=YJ)peer ->Yav(YZ peer)inner ->YaP t top peer/\Yav(YZ peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(YeKf s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yab hp(n2w 32))in*.
destruct(YeKd u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybe s hp r ->forall b len x,YZ r b len ->YB b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)b len x S Cell.
change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;pose proof(YcA s hp _ _ _ _ Rep Base Wide b len S);unfold YB in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaP en next inner)by exact(YqI en hp next inner(Yep s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yd6 en(Yx inner) \/YoP(Yx inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(YcZ(table_arrays_at inner))(table_stride inner)key(Yau inner)).
{ destruct Q as[Z|Res].
- left;unfold Yd6,Yj in*;rewrite(Words inner(proj1 Inner)(Yx inner)88);[exact Z|left;auto|].
pose proof(YiI s hp inner(Yx inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(YeKj en fin next log outer inner pre post key hp rv
(YqI en hp next outer(Yep s en hp outer Row De Be Keep)ltac:(lia))Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Qe(YWo s en hp outer _ _ Row De Keep Owned)Body)
as(top&updated&Pt&A&Grow&R&Id&Width&Done&O&I).
destruct(YeKl en fin next log inner key hp rv Ri
ltac:(unfold Yo;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop&target&Hp&_&_&Id2&_&Linked&Peers).
unfold Yo in Hp,Pt;rewrite Pt in Hp;injection Hp as<-.
assert(Eq:target=updated)by exact(Y5U fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n Yz)by lia;refine(conj A(conj Range(conj(Yh3 fin t top outer Frame R)(conj Id(conj Width(conj(Yh3 fin t top updated Frame Done)_)))))).
split;[change(Yhc(Yl t)(Yx outer)bits(Yf1(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(YUD(Yl t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(YqI en hp next peer(Yep s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved&ApartUpdated).
exact(conj(Yh3 fin t top peer Frame Preserved)ApartUpdated).
Qed.
End Qazq.

Module Qazr.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qazo Qazp QGV Qazq.
Theorem Yeck {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->YmG s tx hp log buf outer rows ->List.In src rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
Yxu s log(w2n n)outer rows ->YkS s log(w2n n)hp outer ->YV7 s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YJ ->
Ya s(strlit "inner")(Yx src) ->Ya s(strlit "key")addr ->YLR s hp src addr ->
YAk YHt s log ->evaluate(YHt,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\
YOl t tx hp log buf(Yx outer)rows(w2n n+1) /\
Yss t log(w2n n+1)(Yv6 t tx(Yx outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&Rs&_);destruct(Rs src Ix)as(Src& (Width&_) &Log&Sep).
pose proof(YiI s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YiI s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YIx s hp log src Src Log)as Away.
destruct(Yeci s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt&Room&Ptr' &Hist').
destruct(List.in_split _ _ Ix)as(pre&post&Split).
destruct(Yecj s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap(YIx s hp log outer Row L)
Away Sep M T K Query ltac:(rewrite<-Split;exact Owned)Run)as(top&row&Pt&A&Grow&R&Id&W&Linked&Own&Index&Rest).
assert(Registry:=YeMc rows src row Ix Id ltac:(congruence)Width).
destruct(Yech s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter&EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(YeKn s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (YHt,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (YHt,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (YHt,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::YeLD row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+refine(conj _(conj(Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
*rewrite Stable by(cbn;tauto);exact Ts.
*lia.
*lia.
*rewrite Stable by(cbn;tauto);exact J.
*rewrite Stable by(cbn;tauto);exact Cap.
*exact(YeLF s t hp top log buf outer rows src row SD Ix Id ltac:(congruence)R Linked Rest).
*rewrite Split;eapply YeJf;[intros v Prev;exact(YeLH pre src post row v ltac:(congruence)Prev)|exact Own].
+eapply YeJh;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix' &Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qazr.

Module Qazs.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qazj Qazr QD0 QGV.
Theorem Yecl {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->Y7 s bs tx msg fence first owns ->YmG s tx hp log buf outer rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
Yxu s log(w2n n)outer rows ->YkS s log(w2n n)hp outer ->YV7 s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(Yx outer) ->YU tx 72 log YJ ->w2n buf+128<=w2n hp ->
Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->YLR s hp outer addr ->
Ya s(strlit "key")key ->eval s YDk=Some(ValWord(n2w 1)) ->
YAk Yqp s log ->evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
exists fresh,Yx fresh=hp/\Yau fresh=32/\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbE/\
YOl t tx hp log buf(Yx outer)(fresh::rows)(w2n n+2) /\
Yss t log(w2n n+2)(Yv6 t tx(Yx outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Rsel:reached Yqp s Yz2 s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached Yqp s YHt u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached Yqp s Ypo s).
{ pose proof(branch_run YDk Ypo(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached Yqp s q st ->YAk q st log).
{ destruct Updates as(Sets&Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply Yn;eassumption. }
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypo,s)=(None,u))in Sel.
destruct(Yecb s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)
as(fresh&FId&Width&Name&Nu&Room& (mid&row&srcs&Reg&Grow&Id&Du&Pu&Ku&Iu) &Hu).
assert(Fresh:Yf1 srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src&Ix&Addr&Size).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(YiI s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:YcY s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YIx s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(YecX s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)
as(_&_&created&Created&_&_&_&_&_&_&_&_&_&_&Empty&_&_&_&_&Loc&_).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbE)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:Yss u log(w2n n+1)(Yv6 u tx(Yx row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite<-Next in Actual,Pu,Ku,Iu.
destruct(Yeck u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YQ _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt&Room2& (stop&out&last&Reg' &More&Id' &D' &P' &K' &I') &Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite<-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qazs.

Module Qazt.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qazo Qazp QGV Qazq QbL Qazr QD0.
Theorem Yecm {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->YmG s tx hp log buf outer rows ->List.In src rows ->
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) ->
Yxu s log(w2n n)outer rows ->YkS s log(w2n n)hp outer ->YV7 s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YJ ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yx src)]) ->Ya s(strlit "key")addr ->YLR s hp src addr ->
YAk Yqp s log ->evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\
YOl t tx hp log buf(Yx outer)rows(w2n n+1) /\
Yss t log(w2n n+1)(Yv6 t tx(Yx outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q(Sets&Dels)Run.
destruct(YaD Yz2 _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(At:reached Yqp s YHt u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:YAk YHt u log)by(split;intros x R;[apply Sets|apply Dels];eapply Yn;eassumption).
unfold Yz2 in Sel;rewrite evaluate_eqn in Sel;cbn[YDk evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcX _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx src))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx src))s)in*.
assert(T:Ya u(strlit "inner")(Yx src))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(Yeck u t tx hp log buf outer rows n src addr ret M(YeLT s u _ _ _ _ _ _ eq_refl Dir)Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qazt.

Module QKw.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp Qawx.
Lemma YuN {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h&_&_&_&H&A&Fit&_).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
apply(YFz s t bs tx msg fence first h h owns Runtime H);[unfold Yo;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|intros x _;rewrite(f_equal(@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QKw.

Module Qazu.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp.

Import Qaah QaxF Qag QH3 Qax9 QaxC QazU QkU.
Lemma Yecn {F} root(start s t:state 64 F)hp log n outer x y ret:
YaP s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbE ->w2n log+YJ<=dimword 64 ->
Ya s(strlit "t")(Yx outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start YeLz s ->evaluate(YeLz,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=Yab hp(n2w(Yau outer))in reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\
YQA s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yx outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye4d root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yau outer)by exact(YeMJ s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma Yeco {F} root(start s t:state 64 F)hp log outer ret:
YaP s hp outer ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx outer) ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists z fin n,let next:=Yab hp(n2w(Yau outer))in reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbE/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s/\be z=be s/\YQA s z hp next log/\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YeM9 root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yy(Yl t)=Yy s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbE)in Room.
assert(V:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=Yx outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem D0 B0 Row)).
destruct(Yecn root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qazu.

Module Qazv.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp QaxF QaxL QaxI QaxE Qazu QaxC Qax9 QH3 QazU QkU Qag.
Theorem Yecp {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=Yx target in
YaP s hp target ->
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
YaP s hp outer ->aligned 3 hp ->
YkS s log(w2n n)hp outer ->88<=w2n log ->YAk root start log ->mapped start ->reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE/\YkS t log(w2n n+1)(Yab hp(n2w(Yau target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YeM9 root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yy(Yl t)=Yy s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaD YeM4 YeLz b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeM5 b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start YeLz b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YkS b log(w2n n)hp outer).
{ unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaP b hp outer)by(exact(YhG s b hp outer Mem Dom Byte Row)).
destruct(YeMK root start b last true YKV hp log n tab(Word x)(Word y)ret outer Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Rt:YaP b hp target)by exact(YhG s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=Yau target)by exact(YeMJ b hp target bytes Rt Tb Read).
split.
- destruct(Yecn root start b last hp log n target(Word x)(Word y)ret Rt Mb
ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room ltac:(pose proof(w2n_lt hp);lia)Tb Old V Tail)
as(z' &fin' &Seen&Pub' &Last&Cl' &Az&Sp&Names&_).
rewrite(f_equal(@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(YecK z' fin' true ret n(YP _ _(proj1 Mstart)_ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite<-Bsize,n2w_w2n.
exact(YeMR root start z fin t YKV log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qazv.

Module Qazw.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp.

Import Qaah QaxF Qag QH3 Qax9 QaxC QazU QkU.
Import Qazu ProtectedGlobal.
Theorem Yecq {F}(s t:state 64 F)hp log outer ret:
YaP s hp outer ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx outer) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/Yo t(Yab hp(n2w(Yau outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(Yeco _ s s t hp log outer ret Row M H Fit Bound J Cap T(reached_root _ _)Run)
as[Same|(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)YKV=true)by(vm_compute;reflexivity).
unfold Yo;rewrite(f_equal(@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(Yab hp(n2w(Yau outer))))).
rewrite(globals_check_sound k _(@YvW F k 16)_ Q z last _(YP _ _(proj1 M)_ _ Site)Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qazw.

Module Qazx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QY QT QU QZ QaC QgO QaxC QH3 QQ Qab Qgr Qac Qag Qaf QJ QiX Qbo QgB QEE QaI QN Qad Qam Qae.

Open Scope N_scope.

Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del")
[Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:
YKV=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:
exists proto,FLOOKUP Yi(strlit "htab_del")=
Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Yecr {F}(s t:state 64 F):
evaluate(journal_increment,s)=(None,t) ->
exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-;exists x;reflexivity.
Qed.

Import QbR.
Theorem Yecs {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists en last value,
reached root start(Yh guestFn_htab_del)en/\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last/\ R en/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yz<=w2n a ->memory en a=memory s a) /\
exists hp next,Yo s hp/\Yo en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false) /\
memaddrs en=memaddrs s/\be en=be s/\YQA s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YeMB root start s t hp log ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)Log Cap Visit Run)
as[Early|(z&finish&next&Here&Pub&Exit&Al&Span&Names&Domain&Byte&Frame&Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(YaD journal_increment(Seq delete_call(panLang.Return(Const(n2w 0))))
z finish ret eq_refl Pub)as(u&Inc&Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(YaD delete_call(panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)
as(after&Call&End).
destruct(Yecr z u Inc)as(count& ->).
set(u:=set_global(strlit "journal_n")count z)in*.
assert(NamesU:globals u=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z|+(strlit "journal_n",count)=
(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:Yo u next).
{ unfold Yo;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(YeXG s u bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(Yc1 u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)
as(body&ls&rt&value&last&Entry&Body&Return&_).
pose proof Entry as(vs&Args&Look&Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto&Decl).
pose proof(YP _ _(proj1 Map)_ _ AtCall)as Code.
pose proof(Yai u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(At:reached root start(Yh guestFn_htab_del)en)
by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:Ya en(strlit "t")tab/\Ya en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end;
[injection Look as<- <-;split;reflexivity|discriminate Look]. }
pose proof(Ycl u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(YjD _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+intros off Fit;unfold Yj;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
*left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+split.
*intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
*exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(Yag false)=FLOOKUP(globals s)(Yag false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem Yect {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists en last value,
reached root start(Yh guestFn_htab_del)en/\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last/\ R en/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yz<=w2n a ->memory en a=memory s a) /\
exists hp next,Yo s hp/\Yo en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
memaddrs en=memaddrs s/\be en=be s/\YQA s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Yecs root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en&last&value&At&Body&End&Live&Table&Operand&Fields&Keep&hp&top&Ptr&Stop&Al&Span&Bs&Ts&_&_&Dom&Byte&Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.

Theorem Yecu {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/exists en last value,
reached root start(Yh guestFn_htab_del)en/\
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
Yl t=Yl last/\ R en/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yz<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Yect root start s t bs pl rows n bo arr tx log
builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en&last&value&At&Eval&End&Live&Table&Operand&Fields&Keep&_)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qazx.

Module Qazy.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 Qawh QiH QeP QIw Qib QaS Qab Qazx QlP Qag.
Theorem Yecv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yav(fun b n=>b=log/\n=YJ)outer ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->
(forall hp,Yo s hp ->YaP s hp outer) ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\aligned 3 top/\w2n top<=w2n Yz/\YaP t top outer/\
Yhc t(Yx outer)bits(Yf1 prior) /\YUD t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(Yecs _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en&fin&rv&At&Del&Frame&_&Te&Ke&_&_&hp&top&H&Ptr&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yy in Early;injection Early as Same Names;destruct Tables as(hp&xs&ys&zs&H&A&Fit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);specialize(Row hp H).
pose proof(YhG s t hp outer Same D B Row)as R.
pose proof(YWo s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold Yo;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(YeJI t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiI s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeKb en fin top outer prior rv(YqI en hp top outer(Yep s en hp outer Row Dom Byte Old)(proj1 Grow))
(YWo s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R&V&Index).
assert(P:Yo fin top)by(unfold Yo;rewrite(QlP.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(Yo(Yl t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(Yh3 fin t top outer Frame R)_))).
change(Yhc(Yl t)(Yx outer)bits(Yf1 prior) /\YUD(Yl t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qazy.

Module Qazz.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 Qawh QiH QeP QIw Qib QaS Qab Qazx QlP Qag Qazy QzD Qkk.
Theorem Yecw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
let bits:=(n2w(Yau outer)*n2w 8)%w in
Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")addr ->
Yo s hp ->YeLC s hp log key outer prior ->Yhc s(Yx outer)bits(Yf1 prior) ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YeLC t top log key outer prior/\
Yhc t(Yx outer)bits(Yf1 prior) /\YUD t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R&JL&Old&Pair).
destruct(Yecv s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(YIx s hp log outer R JL)M T K ltac:(intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)
as(top&Pt&Al&Fit&Row&Own&Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:w2n hp<=w2n top ->
(forall r,List.In r prior ->YaP t top r) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\YeLC t top log key outer prior/\
Yhc t(Yx outer)bits(Yf1 prior) /\YUD t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(Yecs _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yy in Early;injection Early as Same Names;unfold Yo in Pt,H;rewrite Names,H in Pt;injection Pt as<-.
apply Finish;[lia|intros r In;exact(YhG s t hp r Same D B(proj1(Old r In)))].
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:Yo t next)by(change(Yo(Yl t)next);rewrite Exit;change(Yo fin next);unfold Yo;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold Yo in Same,Pt;rewrite Pt in Same;injection Same as<-.
assert(Prefix:forall r,YaP s hp r ->w2n log+YJ<=w2n(Yx r) ->YaP en top r).
{ intros r Before Low;apply(YqI en hp top r);[|lia];apply(Yep s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(YiI s hp r b len Before Seg).
pose proof(YIx s hp log r Before Low log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YvG en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df&_&Bf&_).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q&_&L&Sep).
apply(Yh3 fin t top r Exit);apply(Yep en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c&k&Cs&Start&End).
specialize(Sep c k b len Cs Seg);unfold YB in Cell;unfold YU in Sep;lia.
Qed.
End Qazz.

Module Qb00.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 Qawh QiH QeP QIw Qib QaS Qab Qazx QlP Qag Qazy QzD Qkk Qawn Qazz Qw2 Qvp QeE Qah.
Theorem Yecx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n tx+72<=w2n(Yx outer) ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")addr ->
YmG s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
forall x,YB tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
intros x[Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(YiI s hp outer(Yx outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(Yecs _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yy in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaP en next outer).
{ apply(YqI en hp next outer);[|lia];apply(Yep s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(YiI s hp outer b len R Seg).
pose proof(YIx s hp log outer R JL log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YvG en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeKm s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia].
Qed.
End Qb00.

Module QSg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qc6 QY QT QU Qax Qak Qck Qbl Qdv QbD Qaf Qao QJ Qac QgN QN QaAA Qam.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:
clear_storage=Dec(strlit "outer")One(Yba(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.

Local Definition Yecy(p:prog 64):bool:=
match p with DecCall k _ f[Var Local tab;Var Local key] (Seq(If(Cmp asm.Equal _ _) (panLang.Return _)panLang.Skip) (Seq(If(Cmp asm.NotLower _ _)_ _)_))=>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&
bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key")
|_=>false end.
Local Definition Yecz f:=bool_decide(f=strlit "jdel").
Local Definition Yed0:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition Yed1(xs:list(exp 64)):bool:=
match xs with[Var Local tab;Var Local key]=>
bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr")
|_=>false end.
Definition Y9f(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yecz f|_=>false end.
Local Definition Yed2(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>Yecz f&&negb(Yed1 xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Definition Yed3(p:prog 64):bool:=
match p with Seq a b=>Y9f a&&negb(Y9f b)|_=>false end.

Local Example delete_parent_checked:
forallb(YqF Y9f(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhU Y9f Yed3)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU Y9f Yed3)(fun _=>true)clear_tail=true/\
Y9f clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Yed4 {F}(en s:state 64 F)site:
code en=Yi ->reached clear_tail en site s ->Y9f site=true ->
exists p,reached clear_tail en p s/\Yed3 p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl&Parents&Root&Off).
destruct(Yf8 Y9f Yed3(fun _=>false)Decl Parents
clear_tail en s site Code Root Off Visit Mark)
as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yed3]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Yed3;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Local Example storage_clear_delete_checked:
forallb(YqF Yecy Yecz)(functions guestAst)=true/\
forallb(YaG(YhU Yecy(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU Yecy(fun _=>false))(fun _=>true)clear_storage=true/\
Yecy clear_storage=false/\Yecy journal_del=true/\
forallb(YaG Yed2 clear_callee)(functions guestAst)=true/\
excludes_site Yed2 clear_callee clear_storage=true/\
forallb(YaG Yed3 clear_callee)(functions guestAst)=true/\
scoped_slot(strlit "outer")Yed3 clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_del_decl:
FLOOKUP Yi(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma Yed5 xs:Yed1 xs=true ->xs=Yed0.
Proof.
unfold Yed1;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.

Theorem YW7 {F}(en s:state 64 F)tx:
code en=Yi ->reached clear_storage en journal_del s ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs en(tx+n2w 32)%w/\Yj en tx 32=Word tab/\
Ya s(strlit "t")tab/\Ya s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe&NoOther&Pres).
destruct(Yf8 Yecy(fun _=>false)Yecz Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT Yed2 clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=Yed0).
{ apply Yed5;destruct site;cbn[YN]in Called;try contradiction;
destruct Called as[-> ->];change(negb(Yed1 args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:Y9f site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(YP _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Within)];[rewrite<-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(Yba(strlit "ts")32)=Some ?v|-_=>
destruct(YcNb en(strlit "ts")32 v Read)as(holder&tab&G&Access&Cell& ->)
end.
rewrite Tx in G;injection G as<-.
destruct(Yed4(set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)
as(parent_site&ReachedParent&Parent).
pose proof(YbQg(strlit "outer")Yed3 clear_callee NoOther clear_tail Pres
(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:Ya caller(strlit "outer")tab).
{ unfold Ya;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(Ye9 key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.

Theorem Yed6 {F}(en s:state 64 F):
code en=Yi ->reached clear_storage en journal_del s ->
exists site caller,reached clear_storage en site caller/\Y9f site=true/\
Yl s=Yl caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Yf8 Yecy(fun _=>false)Yecz Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QSg.

Module Qb01.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 Qawh QiH QeP QIw Qib QaS Qab Qazx QlP Qag Qazy QzD Qkk Qawn Qazz Qw2 Qvp QeE Qah.
Theorem Yed7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n tx+72<=w2n(Yx outer) ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")addr ->
YmG s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,w2n hp<=w2n top/\YmG t tx top log key outer prior/\YUD t outer prior.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
destruct(Yecw s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret
Tables Lo Hi J Cap M T K H Dir Owned Run)as(top&Pt&Al&Size&Done&Own&Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(YiI s hp outer(Yx outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yq by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(Yecs _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yy in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaP en next outer).
{ apply(YqI en hp next outer);[|lia];apply(Yep s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(YiI s hp outer b len R Seg).
pose proof(YIx s hp log outer R JL log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YvG en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeKm s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yan t tx 32(Yx outer)).
{ split;[rewrite Dom;exact Valid|unfold Yj in*;change(memory t x=panSem.Word(Yx outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf&Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(Yap _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(Yap _ _(proj2 Jf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(Yap _ _(proj2 Cf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QSg.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
End Qb01.

Module Qb02.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG.
Theorem Yed8 {F}(s t:state 64 F)tx hp top log outer rows count:
w2n tx+72<=dimword 64 ->w2n log+YJ<=dimword 64 ->count<=YbE ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->YeLp s t tx log ->
Yss s log count(Yv6 s tx(Yx outer)rows) ->
Yxu s log count outer rows ->YkS s log count hp outer ->YV7 s tx log count hp rows ->
Yss t log count(Yv6 t tx(Yx outer)rows) /\
Yxu t log count outer rows/\YkS t log count top outer/\YV7 t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt Size;destruct(YxY log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Frame;right;unfold YB;rewrite Yq by lia;lia. }
assert(Move:forall r,YeMY hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab&key&old&T&K&V&Cases).
exists tab,key,old;rewrite !(Word _)by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(YeMX s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia)Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _)by lia;exact(Ptr i Lt)|split].
+apply(YKZ s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(YeMZ hp outer top outer key(Move outer))|exact Keys].
intros i off Lt[->| ->];apply Word;lia.
+refine(YeMb s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb02.

Module Qb03.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG Qazv Qazw Qb00 Qb01 QaxN Qag Qb02.
Theorem Yed9 {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:
Yam s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n tx+72<=w2n(Yx outer) ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")addr ->
YmG s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=YbE ->
Yss s log(w2n count)(Yv6 s tx(Yx outer)rows) ->Yxu s log(w2n count)outer rows ->
YkS s log(w2n count)hp outer ->YV7 s tx log(w2n count)hp rows ->
88<=w2n log ->YAk(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,Yo t top/\w2n hp<=w2n top/\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbE/\
((c=count/\top=hp) \/(w2n c=w2n count+1/\top=Yab hp(n2w(Yau outer)))) /\
YmG t tx top log key outer rows/\Yss t log(w2n c)(Yv6 t tx(Yx outer)rows) /\
Yxu t log(w2n c)outer rows/\YkS t log(w2n c)top outer/\YV7 t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(Yed7 s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top&Grow&Dt&Index).
pose proof D as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof Dt as(_&_&_&_&Ht&_).
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yy t=Yy s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yo in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+rewrite G;exact C.
+refine(Yed8 s t tx hp hp log outer rows(w2n count)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=Yab hp(n2w(Yau outer))).
{ destruct(Yecq s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold Yo in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=Yab hp(n2w(Yau outer)))in*.
assert(Save:forall r,YaP s hp r ->YkS s log(w2n count)hp r ->
FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<YbE/\YkS t log(w2n count+1)top r).
{ intros r R Past;destruct(Yecp _ s s t hp log count ret outer r Row M H Fit ltac:(lia)Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End&Room&Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbE with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=YbE)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+destruct(YeMW s t hp log count(Yx outer)ret(Yv6 s tx(Yx outer)rows)M H Fit ltac:(lia)Log Limit C T(or_intror(or_introl eq_refl))Hist Low Updates Run)
as[Bad|(_&_&_&_&_&_&Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab&copied&old&W1&W2&W3&Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite(Yecx s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct(YeMO s t hp log count(Yx outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
*split;[exact Ks|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qb03.

Module Qb04.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah Qa9 QIE QdI QFg.
Lemma YedA {F}(s:state 64 F)hp r b n:
YaP s hp r ->YZ r b n ->w2n(Yx r)<=w2n b.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb04.

Module Qb05.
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
Import QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaxA Qawd QarH QAE Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QGp.

Import Qaah QaxF Qag QH3 Qax9 QaxC QazU QkU.
Import Qazu ProtectedGlobal.
Import QiX QazR.
Lemma YedB {F}(s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(Yd4a _ s s t hp log tab ret M H Fit Bound J Cap T(reached_root _ _)Run)
as(z&fin&top&m&Site&Ev&Exit&Cl&A&Range&Nm&Room&G&_).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YecK z fin false ret n(YP _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma YedC {F}(s t:state 64 F)hp log n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(YecG s t ret M ltac:(exists(n2w YbE);split;[exact Cap|right;reflexivity])Run)
as[Same|(_&m&Nm&Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
destruct(YeMB _ s s t hp log ret M H Fit Bound J Cap(reached_root _ _)Run)
as[Same|(z&fin&top&Site&Ev&Exit&A&Range&G&_)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YecK z fin true ret n(YP _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qb05.

Module Qb06.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qc6 QY QT QU Qax Qak Qck Qdv QbD Qac Qaf Qao QJ QN Qam QgN.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation setter:= (Yh guestFn_htab_set).

Local Definition YedD(p:prog 64):bool:=
match p with Dec a _ _(Dec b _ _(DecCall c _ f _(Dec _ _ _ _)))=>
bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&
bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition YedE:=[Yba(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition YedF(xs:list(exp 64)):bool:=
match xs with[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&
bool_decide(k=strlit "k")&&bool_decide(v=n2w 1)
|_=>false end.
Local Definition YedG(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(YedF xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Example storage_clear_set_checked:
forallb(YqF YedD is_set)(functions guestAst)=true/\
forallb(YaG(YhU YedD(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU YedD(fun _=>false))(fun _=>true)clear_storage=true/\
YedD clear_storage=false/\YedD setter=true/\
forallb(YaG YedG clear_callee)(functions guestAst)=true/\
excludes_site YedG clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example table_set_decl:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YedH xs:YedF xs=true ->xs=YedE.
Proof.
unfold YedF;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G&Off) &Name) &Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.

Theorem Y0H {F}(en s:state 64 F)tx:
code en=Yi ->reached clear_storage en setter s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs s(tx+n2w 24)%w/\Yj s tx 24=Word tab/\
Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Yf8 YedD(fun _=>false)is_set Decl Parents
clear_storage en s setter Code Root Off Visit Mark)
as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT YedG clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=YedE).
{ apply YedH;destruct site;cbn[YN]in Called;try contradiction;
destruct Called as[-> ->];change(negb(YedF args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Yba(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Yba(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcNb caller(strlit "ts")24 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(Ye9 key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qb06.

Module Qb07.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE QIE QdI QFg Qb04 Qb01 Qb06 Qax0 Qbg Qeu Qag QaR Qa9 Qby Qah.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\
FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
End Qb07.

Module Qb08.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG Qb9 QIE QaQ Qb06 Qyw Qb07 Qb02 Qax6 Qah.
Definition YedI {F}(s:state 64 F)tx hp log outer rows n:=
FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=YbE/\
Yss s log(w2n n)(Yv6 s tx(Yx outer)rows) /\Yxu s log(w2n n)outer rows/\
YkS s log(w2n n)hp outer/\YV7 s tx log(w2n n)hp rows.
Theorem YedJ {F}(s:state 64 F)bs tx msg fence first owns hp spec r:
Y7 s bs tx msg fence first owns ->Yo s hp ->List.In spec tx_rows ->
Yan s tx(record_offset spec)(Yx r) ->Ybe s hp r ->Yav owns r.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H I Sl Ready.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeLr s tx _ _ spec _ Tr I Sl)as(q&Q&Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ&Apart).
assert(q=r)by exact(Ya7 s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qb08.

Module Qb09.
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
Import Qbg QaB QT Qaag QU QaC QgO Qth QQ QbD QJ Qac Qfd QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaah QaxA Qawd QarH Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QaxB QaxD QaxE Qab Qaa Qag QH3.

Import QaxG QaxH QaxI QaxJ QGp QHU QAE QZ QaO QaxL Qcq QaS QaxP.
Lemma YedK {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:
let p:=if deleting then YKV else YFw in
mapped s ->88<=w2n log ->w2n log+YJ<=dimword 64 ->n<=YbE ->YAk root s log ->
reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->
Yo z before ->w2n before<=w2n Yz ->Yo t after ->
YkS z log n before row ->YkS t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:YeMF p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(YeMR root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:YaJ(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(Yho p z fin(w2n before)ret(YP _ _(proj1 M)_ _ Site)
ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)Floor Run)as(top&Ptr&Grow&_).
unfold Yo in Final;rewrite(f_equal(@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as<-.
intros i I Target;destruct(Keep i I Target)as(key&K&stop&A&B&L&R&Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem YedL {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaP s hp row ->aligned 3 hp ->
YkS s log(w2n n)hp row ->88<=w2n log ->YAk(Yh guestFn_jset)s log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YkS t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeML _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys).
exact(YedK false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem YedM {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaP s hp row ->aligned 3 hp ->
YkS s log(w2n n)hp row ->88<=w2n log ->YAk(Yh guestFn_jdel)s log ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s \/YkS t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeMM _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as[Same|(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys)];[left;exact Same|right].
exact(YedK true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qb09.

Module Qb0A.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QiX QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG Qb08 Qb09 Qb05 Qb02 Qag.
Theorem YedN {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:
let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in
mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->YmG s tx hp log buf outer rows ->
YedI s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->
Yv6 s tx(Yx outer)rows tab hp ->
YAk body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yo t top ->(forall a,YB tx 72 a ->memory t a=memory s a) ->
exists c,(c=n \/w2n c=w2n n+1) /\YedI t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C&Cap&Hist&Ptr&Keys&Inner)T K Good U Run Final Words.
destruct Dir as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof(YiI s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yy t=Yy s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yo in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(Yed8 s t tx hp hp log outer rows(w2n n)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap(N.le_refl _)Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbE).
{ destruct deleting;[destruct(YedC s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C Run);tauto|exact(YedB s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count&Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbE with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:Yss t log(w2n n+1)(Yv6 s tx(Yx outer)rows)).
{ destruct deleting.
- destruct(YeMW s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p&z&_&_&_&_&Done)];tauto.
- destruct(YeMV s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p&z&_&_&_&_&Done);exact Done. }
assert(Save:forall r,YaP s hp r ->YkS s log(w2n n)hp r ->YkS t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(YedM s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(YedL s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+intros i I;destruct(Tables i I)as(q&copied&old&W1&W2&W3&Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite Words;[exact Word|]. unfold YB;rewrite Yq by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct deleting.
-- destruct(YeMO s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(YeMN s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
*split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qb0A.

Module Qb0B.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG QgO QIE Qb04 QiX QIN.
Theorem YedO {F}(s t:state 64 F)tx hp next log buf outer rows n:
YmG s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+YJ<=w2n tx ->
aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->
memaddrs t=memaddrs s ->be t=be s ->YQA s t hp next log ->
YmG t tx next log buf outer rows/\forall a,YB tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_&_&_&_&_&_&_&_& (R&Ord&Rs&_) &_).
assert(Tx:forall a,YB tx 72 a ->memory t a=memory s a)by(intros a[L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(YeLK s t tx hp next log buf outer rows D TxEnd ltac:(unfold Yo;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Al Size ltac:(intros k[<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]Cell;[exact(Tx a Cell)| |].
+pose proof(YiI s hp outer b len R Seg);pose proof(YedA s hp outer b len R Seg);unfold YB in Cell;apply Mem;[left;lia|lia].
+destruct(Rs r I)as(Rr&_&Or&_);pose proof(YiI s hp r b len Rr Seg);pose proof(YedA s hp r b len Rr Seg);unfold YB in Cell;apply Mem;[left;lia|lia].
Qed.
End Qb0B.

Module QTn.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG QgO QIE Qb04 QiX QIN.
Lemma YedP {F}(s t:state 64 F)hp next log r:
Ybe s hp r ->Yav(fun b n=>b=log/\n=YJ)r ->
w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->YQA s t hp next log ->
Ybe t next r.
Proof.
intros(Base&W&Wide&Live)Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(Yly s t hp next _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(YcA s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End).
pose proof(Apart log YJ b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold YB in Cell;unfold YU in Gap;[left;lia|lia].
Qed.
End QTn.

Module Qb0C.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG QgO QIE Qb04 QiX QIN Qb05 Qb08 Qb0A Qb0B QTn Qyw.
Theorem YedQ {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YJ<=w2n tx ->
YmG s tx hp log buf outer rows ->YedI s tx hp log outer rows n ->
Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ya s(strlit "value")val ->
Yv6 s tx(Yx outer)rows tab hp ->YeLe s tx hp log outer rows ->
YAk(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top/\w2n c=w2n n+1/\YmG t tx top log buf outer rows/\YedI t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(YDf _ s s t hp log(Yx r)addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K V(reached_root _ _)Run)
as(en&fin&rv&next&old&At&Ev&Exit&Cl&Te&Ke&Ve&Al&Size&Room&G&Dom&Byte&Mem).
destruct(YedO s en tx hp next log buf outer rows(old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybe en next r).
{ refine(YedP s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:Yav(YeLJ tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(YeLL en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia)Re Sep Me Te Ke Ve Ev)as(top&Grow&Done).
pose proof(YeLT fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YB tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YGT en fin next r addr val rv a Re(proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size)Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(Yfg _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(YedN false s t tx hp top log buf outer rows n(Yx r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
destruct(YedB s t hp log n(Yx r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit(proj1 Hist)T Run)as(N&Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as<-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbE with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qb0C.

Module Qb0D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9 Qcp.

Import QJG Qbo QfV QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QazO Qxw QLV Qas Qaq Qd5 Qbj QiX QgO Qoh QG QkU QaC QrX QaI QQ.
Local Opaque Yi guestAst evaluate.
 
Theorem YedR {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/
exists q,List.In q(L++(old++fresh)++warm) /\Yx q<>Yx r/\YZ q b len) ->
YB b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YDf root start s t hp log(Yx r)key value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydi,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YZ q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcA s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YZ q c k ->YB c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YJ c k Ol Sg)as Sp.
apply Jf;unfold YB,YU in*;lia. }
assert(Gen:YcY en next owns G).
{ apply(YkD s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]];
[apply Bnd;unfold owns,YS,Yah,Ydi,Ybq;left;left;left;split;reflexivity|apply Bnd;unfold owns,YS,Yah,Ydi,Ybq;left;right;split;reflexivity|apply Bnd;unfold owns,YS,Yah,Ydi,Ybq;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:Yav(fun c k=>c=b/\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,YS,Yah,Ydi,Ybq;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,YS,Yah,Ydi,Ybq;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,YS,Yah,Ydi,Ybq;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(Yfg _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Ykj en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]];[apply Jf;unfold YB in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import Qb0C QIN Qb08 QaxI QCF QED QDy Qw2 QtN.
Lemma YedS {F}(s:state 64 F)tx log address xs ys count:
(forall ptr,Yf1 xs ptr ->Yf1 ys ptr) ->
Yss s log count(Yv6 s tx address xs) ->Yss s log count(Yv6 s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab&k&v&W&K&V&Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
 
End Qb0D.

Module Q7x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QO2 Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQy Qjh Qzu QNw QkU QPm QNN QO7 QQr Qxw QSD Qayd QHy QED QDy QCF QtN Qaq Qth QZ Qd1.
Local Opaque Yi guestAst evaluate.
 
Theorem YedT {F}(e:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbE ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YOl e tx floor log kbuf address prior(w2n rn) ->
Yss e log(w2n rn)(Yv6 e tx address prior) ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YeZZ e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
forall w,witer QkU.journal_guard journal_body e w ->
YeZd e w tx floor log kbuf address prior rn/\YeZZ w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(YeZe e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx&Ox&Dx);split;[exact(YeZC x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(YeZV x y tx log E Ox)|exact(YeZY x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(YeZf e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key
Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(YeZg e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first
M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
 
Theorem YedU {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbE ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YOl e tx floor log kbuf address prior(w2n rn) ->
Yss e log(w2n rn)(Yv6 e tx address prior) ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yam e bs pl rows n bo arr tx log builder msg fence first ->YtQ e tx log ->
Yue e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p) ->
witer QkU.journal_guard journal_body e w ->
YrL w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YedT e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(Yea0 e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,prior,(List.filter(fun r=>bool_decide(Yau r=32))rws).
assert(Cc:w2n count<=YbE)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(YxY log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YgQ log i)off=Yj e(YgQ log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YB;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in*;rewrite Keep;[exact Gc|left;unfold YB;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
 
End Q7x.

Module QRM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QCF QED QDy QQy Qjh Qzu QNw QkU QQr Qxw QSD Q7x Qay.
Local Opaque Yi guestAst evaluate.
Lemma YedV {F}(u:state 64 F)args b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")args b ls rt ->
b=Yh guestFn_state_restore.
Proof.
intros C(vs&_&Lk&_).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as<- _ _;reflexivity|discriminate Lk].
Qed.
 


 


Import Qbp.
 
Theorem YedW {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YrL y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0&pr0&L0&N0&C0&D0&T0&R&O0).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(YeaC x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yo in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QRM.

Module Q75.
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
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import Qac Qag QJ Qbw QdP Qbq QaU.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
 
Lemma YedX f args tag key h:tag=strlit "EvmErr" ->
YcE root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
YdW root start P h ->YdW root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(same u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End Q75.

Module QMu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnf Qak Qab Qao QN QT Qe2 QOQ Q75 QhB Qbw QdP Qbg Qag Qac QaU Qbq Qaa QG QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p||ev_store p.
Definition YedY(handler:prog 64->bool)(p:prog 64):bool:=match p with
|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont")
|panLang.Return _=>true
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
YeR handler(YEy finish_allow)h
|_=>base_leaf p end.


Definition return_value(dv:exp 64)(offset:N):bool:=match dv with
|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty")
|Const w=>(offset=?128) &&(w2n w=?0)
|_=>false end.
Definition YedZ(p:prog 64):bool:=match p with
|panLang.Store de dv=>match Yjn de with Some k=>return_value dv(w2n k)|None=>false end
|_=>false end.
Definition Yeda p:=base_leaf p||YedZ p.
Example return_finish_checked:YeR(YedY Yeda)(YEy finish_allow)(Yh guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.




Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Lemma Yedb handler p:YedY handler p=true ->base_leaf p=true \/
(exists k e,p=Assign Global k e/\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/
exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\tag=strlit "EvmErr" /\f=strlit "create_finish" /\
YeR handler(YEy finish_allow)h=true.
Proof.
intros L;destruct p;cbn[YedY]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with|-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag[key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L&C);apply andb_true_iff in L as(T&Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.




Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->YdW root start P(Assign Global k e).
Hypothesis store:forall de dv,YedZ(panLang.Store de dv)=true ->YdW root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcE root start P site f args.

Local Lemma Yedc p:base_leaf p=true ->YdW root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(Ydk _(YbQ 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.

Local Lemma Yedd p:Yeda p=true ->YdW root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(Yedc p H)|].
destruct p;cbn[YedZ]in H;try discriminate H;now apply store.
Qed.

Theorem Yede:YdW root start P(Yh guestFn_finish_child).
Proof.
refine(Yd5N root start P transfer(YedY Yeda)_ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(Yedb Yeda p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(Yedc p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;
match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply(YedX root start P framed);[reflexivity| |].
+apply calls;[reflexivity|cbn;split;reflexivity].
+exact(Yd5N root start P transfer Yeda Yedd finish_allow calls mapped_start h H).
Qed.
End Effects.
End QMu.

Module QQz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q75 QdP Qbg Qe2 QOQ QhB Qds Qip QDT Qbq QaU Qbw Qag QtB QbX Qbp Qad.
 

Definition finish_names:=QMu.finish_names.
Definition finish_allow:=QMu.finish_allow.
Definition base_leaf:=QMu.base_leaf.
Definition ev_store:=QMu.ev_store.
Definition handler_leaf:=QMu.handler_leaf.








Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma Yedf(x y:state 64 F):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(YedW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcE root start P site f args.
 
Hypothesis placed:forall de dv(s:state 64 F)dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n Yz ->misses_words y dst(flatten v).






 


End FinishChild.
End QQz.

Module QGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qe8 Qbw QaU.
Local Opaque Yi guestAst evaluate.
Example restore_quiet:YeH(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
 


Import QcR QdP Qbg Qe2 QOQ Qbq Qag QbX QQ.


Definition no_calls(_:funname):=false.




Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
 


Import QtB Qbp Qad.
 












 


Import Qhz QGi QBl Qgl QkD Qkr ProtectedGlobal QZ QY.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
 




 






Import Q5G Qaf.


 








 






 
End QGX.
