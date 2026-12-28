From Candidate Require Import ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0047 ProofBatch0012 ProofBatch0022 ProofBatch0026 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0034 ProofBatch0043 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0061 ProofBatch0057 ProofBatch0094 ProofBatch0080 ProofBatch0041 ProofBatch0078 ProofBatch0062 ProofBatch0063 ProofBatch0027 ProofBatch0030 ProofBatch0028 ProofBatch0070 ProofBatch0019 ProofBatch0073 ProofBatch0058 ProofBatch0011 ProofBatch0007 ProofBatch0003 ProofBatch0025 ProofBatch0045 ProofBatch0020 ProofBatch0081 ProofBatch0084 ProofBatch0092 ProofBatch0089 ProofBatch0065 ProofBatch0088 ProofBatch0082 ProofBatch0060 ProofBatch0059 ProofBatch0087 ProofBatch0077 ProofBatch0071 ProofBatch0067 ProofBatch0072 ProofBatch0066 ProofBatch0064 ProofBatch0010 ProofBatch0033 ProofBatch0068 ProofBatch0031 ProofBatch0069 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0076 ProofBatch0074 ProofBatch0075 ProofBatch0090 ProofBatch0086 ProofBatch0079 ProofBatch0085 ProofBatch0083 ProofBatch0093 ProofBatch0091.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QdtC.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qa6.
Import Qkj.
Import QapW.
Import QacW QcZB.
Import QBD Qagi QgW QbA Qgn.
Import QlT Qcj.
Import QdtB QcZC Qgf.
Theorem Yjag input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists after last frame msg te before returned out tx log builder target,Ya sys(strlit "target")target /\memory after target=memory sys target /\Yj after msg 104=panSem.Word target /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\(Yah bs tx /\w2n YF<=w2n bs) /\YaV after bs pl rows n bo arr tx log builder /\(exists fence first,YcR after bs pl rows n bo arr tx log builder msg fence first /\Yee after bs pl rows n bo arr tx log builder msg fence first /\exists hp other,Yo after hp /\YawA after hp msg other /\Ybf after frame msg /\(exists a b,YeH after hp frame a b /\w2n bs<=w2n(Yv a) /\w2n bs<=w2n(Yv b)) /\YOB after frame 168 264 /\YOB after frame 176 272) /\(YfK after msg bs /\Yc8 after frame msg) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX before /\Ya before(strlit "out")out /\Yl before=Yl returned.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(Yjam input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder & target & Target & Operand & Code & Low & High & Site & Body & Name & Empty & Order & G & (fence & first & Warm & Ix & h0 & other & H0 & Access & OrderEn) & Inputs & I & Out & Frame & _).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaN _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(YhwC input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(Yn _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))
as(after & last & Tail & Exec & Ch & Layout & Packet & Link & Env & Active & h & Prefix & Handle).
pose proof(Ygly en after bs pl rows n bo arr tx log builder msg fence first h h G Warm Ix Prefix)as Ia.
pose proof(YBJ en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as WarmA.
pose proof(YYP en after msg bs h h Inputs Prefix(YNe en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix))as ArgsA.
assert(Room:w2n msg+176<=w2n h)by(exact(YNe en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
assert(Eh:h0=h)by(destruct Prefix as[H _ _ _ _ _ _ _ _];unfold Yo in H,H0;rewrite H in H0;injection H0 as E;exact(eq_sym E)).
subst h0;pose proof(YgiN en after h h msg other Access Room Prefix)as Aafter.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
pose proof G as(heap & o & f & Heap & _ & _ & BsFit & TxFit & _);unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
destruct(Handle fence first Warm)as(WarmHandle & Storage & SavedA & SavedB).
assert(Account:Y8(memory after)frame 168=Y8(memory after)msg 152).
{ destruct WarmHandle as(tab & Ev & ChA & MsA);unfold Yj in ChA,MsA;unfold Y8;rewrite ChA,MsA;reflexivity. }
pose proof(Ye5l after h msg frame other Aafter(proj1 Layout)(proj2 Span)Account Storage)as(acc & stor & RowsPair).
assert(OrdA:Ybx after msg)by(apply(YqU en after msg ltac:(pose proof(w2n_lt h);lia));[intros addr[Lw Hw];apply Keep;lia|exact OrderEn]).
assert(Both:exists a b,YeH after h frame a b /\w2n bs<=w2n(Yv a) /\w2n bs<=w2n(Yv b)).
{ exists acc,stor;split;[exact RowsPair|];pose proof RowsPair as(Pa & Pb & _);rewrite Pa,Pb,Account,Storage;destruct WarmA as(_ & _ & _ & _ & _ & _ & _ & BF & TF & MF & _);unfold Ybx in OrdA;lia. }
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));exact Operand|split;[unfold Yj;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]|]]];exact(conj(Yn _ _ _ _ _ _ Site Tail)(conj Exec(conj Ch(conj Layout(conj Packet(conj Link(conj Env(conj Order(conj Active(conj(ex_intro _ fence(ex_intro _ first(conj WarmA(conj Ia(ex_intro _ h(ex_intro _ other(conj Hp1(conj Aafter(conj(conj Account Storage)(conj Both(conj SavedA SavedB)))))))))))(conj(conj ArgsA WarmHandle)(conj I(conj Out Frame))))))))))))).
Qed.
End QdtC.

Module QcGQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgn QbX QaA Qdm Qb2 QCy QgW Qcj QY QT Qkj QU Qdh Q9k Qck Q7E Qe3 Qan QaN QdtC Qb4 QacW QaQ Qa6 Qfc QmN Qgf Qai Qbn Qaf QJ Qac QaS Qcrk Qft Qaa QN Qar QG QgS Qaz QbJ QdE Qad Qlz QU5 QeC QkO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qfd Qe9.
Theorem Yeco input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->lower<=clock first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\YEB first bo arr(n2w 0) /\forall fin ret,
evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists after last frame msg te before returned out tx log builder target,Yj after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached(Yh guestFn_process_unchecked_system_transaction)first prepared post -> Ypc post frame rc /\spendable post frame+fee=30000000) /\Ya first(strlit "target")target /\Yj after msg 104=panSem.Word target /\
(forall q probe,reached QG.entry_call start q probe ->memory probe target=memory after target ->YPk probe target) /\
reached(Yh guestFn_process_unchecked_system_transaction)first Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\(Yah bs tx /\w2n YF<=w2n bs) /\YaV after bs pl rows n bo arr tx log builder /\(exists fence first_tab,YcR after bs pl rows n bo arr tx log builder msg fence first_tab /\Yee after bs pl rows n bo arr tx log builder msg fence first_tab /\exists hp other,Yo after hp /\YawA after hp msg other /\Ybf after frame msg /\(exists a b,YeH after hp frame a b /\w2n bs<=w2n(Yv a) /\w2n bs<=w2n(Yv b)) /\YOB after frame 168 264 /\YOB after frame 176 272) /\(YfK after msg bs /\Yc8 after frame msg) /\
reached(Yh guestFn_process_unchecked_system_transaction)first YeX before /\Ya before(strlit "out")out /\Yl before=Yl returned.
Proof.
intros D start At First Frame Cut U P.
pose proof(Yn _ _ _ _ _ _ At First)as Root.
destruct(YajB input ctxt s0 k first lower D Root Cut U P)
as(b0 & f0 & hdr & bo & arr & pl & rows & n & bs & At0 & _ & Frame0 & _ & J0 & Input & KeyEnd & Head & I0 & B0).
assert(b0=b)by exact(YfZ start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yl first=Yl f0)by congruence.
assert(Journal:YEB first bo arr(n2w 0)).
{ change(YEB(Yl first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:YrC first bs).
{ change(YrC(Yl first)bs);rewrite F;exact I0. }
assert(Builder:YTn first(w2n arr+128)).
{ change(YTn(Yl first)(w2n arr+128));rewrite F;exact B0. }
pose proof(YmH input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(Ybwg b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
assert(HeapFloor:YaG(w2n(YE bs)+64)(globals first)).
{ destruct Journal as(hp & key & log & b0 & tab & _ & _ & _ & _ & _ & _ & _ & Gap & (_ & _ & (h & Ptr & Fit) & _) & _);exists h;split;[exact Ptr|lia]. }
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret Run Time.
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(Yjag input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Initial HeapFloor Floor KeyLo)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & target & Target & Word & Code & Rest).
pose proof Rest as(Child & Exec & _ & Layout & _).
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)first preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Ye14 input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Floor KeyLo)
as(a & z & c & m & rc & g & A & E & _ & RootAt & _ & Paid & _ & _ & _ & finish & fee & value & _ & Fee & _ & _ & _ & _ & All & _).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(a=after)by(exact(YLP first a after(YN _ _ Cs _ _(Yn _ _ _ _ _ _ At First))A Prep));subst a.
rewrite Exec in E;injection E as <- _.
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Paid|];split;[exists rc,fee;exact(conj Fee All)|];split;[exact Target|];split;[exact Code|split;[|exact Rest]].
intros q probe Reach Eq;apply(Ydvz input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P q probe Reach);now rewrite Eq,Word.
Qed.
End QcGQ.

Module QdtD.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import QKy Qjn QgW Qcj QD8 QsA QbA.
Import Qy7 Qce Qayj QU9 Qc8.
Import QaMg QcK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.

Import Qapb.
End QdtD.

Module QdtE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Lemma heap_away_child child a:YG child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YkBh {F}(s t:state 64 F)child a:
mapped s ->YG child ->YD s child ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(Ybxm,s)=(None,t) ->
locals t=locals s /\YD t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L0).
destruct(YBw en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YD mid child);unfold YD;rewrite(YbD _ _(Ybw _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Ycyn en mid child left spill v Ev L0 S Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YiZv {F}(s t:state 64 F)child err a:
mapped s ->YG child ->YD s child ->Ya s(strlit "perr")err ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->
evaluate(Ybsf,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YBw en child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L0).
destruct(YBw en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent & S).
apply(Ycon en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma Yh2N {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->a<>(msg+n2w 48)%w ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfl(strlit "ev")200)(Const(n2w 0)))(Seq Ybxm(Seq Ybsf YaoQ))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(Ybi _ _ _ _ First)as(Lu & Gu),(Ybi _ _ _ _ Second)as(Ly & Gy).
assert(Eu:YD u child)by(unfold YD;rewrite Gu;exact Ev).
assert(Ey:YD y child)by(unfold YD;rewrite Gy;exact Eu).
destruct(YbE _ _ _ _ _ _(Ybc s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_ & _ & Wu).
destruct(YbE _ _ _ _ _ _(Ydy u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_ & _ & Wy).
pose proof(YP _ _ _ _ First M)as Mu;pose proof(YP _ _ _ _ Second Mu)as My.
destruct(YkBh y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YiZv z last child err a(YP _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YaGb YaoQ last a(proj1(YP _ _ _ _ Halt(YP _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YaoQ eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply Low;lia].
Qed.
End QdtE.

Module QdtF.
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
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB Qap QbA QfY QsA QbbW Q2z.
Import Qa6 Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Import Qbf Qa4 QtZ.
Lemma Yh20 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YeH s floor child a b ->Ybf s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[48] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
YeH t hp child a b /\Ybf t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fence & Top & First & _).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[48] ->i<=168)by(intros i[<-|[]];lia).
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Sep;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End).
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YS in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)child i)by(intros i I;unfold Y8;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[]];lia]. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold YeH;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybf in *;rewrite !C,!M by auto;exact L.
Qed.
End QdtF.

Module QdtG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Import QaGv Qac QdH QaCC QaJH Qak6 QAE Qai Qjm QzA.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Q4B QaA QbC QawZ QdtE QdtF QgW Qcj QsA QaG Qau.
Theorem Yh2H {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->YaR s bs tx msg fence first owns ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run Rt R L.
pose proof G as(hp & _ & _ & _ & H & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(Yh20 s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt H R L Dom Byte).
- intros addr Bound Away;exact(YaAj s t child msg bank err rv addr M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
- intros j J;unfold Yj;apply(Yh2N s t child msg bank err rv _ M Fr Ev Msg Bank Err);try exact Run.
+ intros off Small X Y Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(w2n hp<=scratchStart)in Hi;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YjDv {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
owns fence(w2n first-w2n fence) ->YaR h bs tx msg fence first owns ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->(forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->YeH h floor child a b ->Ybf h child msg ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run Cover R L.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Ycop start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u(proj1 Mh)Snap Call)as(Frame & Names).
assert(Gu:YaR u bs tx msg fence first owns)by(change(YaR(Yl u)bs tx msg fence first owns);now rewrite Frame).
apply(Yh2H u t child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b(YP _ _ _ _ Call Mh)Fr);try assumption.
- change(YD(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
- apply Y84;exact(YzY u bs tx msg fence first owns _ Cover Gu).
- exact(Yh5 h u _ _ _ _ Frame R).
- exact(Ym7 h u _ _(f_equal(@memory _ _)Frame)L).
Qed.
End QdtG.

Module QdtH.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import QKy Qjn QgW Qcj QD8 QsA QbA.
Import Qy7 Qce Qayj QU9 Qc8.
Import QaMg QcK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.

Import Qapb.
Import Qcrg Qcrh QyH Qgf.
Import QapE Qet QbQ.
End QdtH.

Module QdtI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QaGt QaHn QcP Qae Qad Qab QMu Qa2 Qel.
Import QaGv Qac QdH QaCC QaJH Qak6 QAE Qai Qjm QzA.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yw7)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qag QaZQ Qgf QyH QaA QaG QcVW QaoM Qhk Qaaf QbA.
Theorem Yh2V {F}(s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first bank err rv:
mapped s ->YG child ->YD s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yw7,s)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Msg Bank Err((Rt & Code & Idx) & Ord)G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 4)Yw7 Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YfDO s t child bs tx msg fence first _ bank err rv M Fr Ev Msg Bank Err(or_intror(conj eq_refl eq_refl))G Run)as Gt.
assert(Pt:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a L Away;exact(YaAj s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia)Away Run)).
split;[split;[exact(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ Gt)|eapply(YcgS s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros a Fit Away;apply Keep;[exact Fit|apply Away;lia]]]|].
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j=152 \/j=160 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j J;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|intros E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Ord.
Qed.
Theorem YjDw {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
Yee h bs pl rows n bo arr tx log builder msg fence first ->YcR h bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P At Time Fr Ev Msg Snap Ix G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Ycop start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u(proj1 Mh)Snap Call)as(Frame & Names).
assert(Gu:YcR u bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl u)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
pose proof(lookup_handles_data h u bs pl rows n bo arr tx log builder msg fence first Ix(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Iu.
apply(Yh2V u t child bs pl rows n bo arr tx log builder msg fence first bank err rv(YP _ _ _ _ Call Mh)Fr);try assumption.
- change(YD(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End QdtI.

Module QdtJ.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import QKy Qjn QgW Qcj QD8 QsA QbA.
Import Qy7 Qce Qayj QU9 Qc8.
Import QaMg QcK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.

Import Qapb.
Import Qcrg Qcrh QyH Qgf.
Import QaXK Qb82.
Import QbW2.
Import Qcri Qbh.
Theorem YjHD input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
YeH s hp0 child account storage ->Ybf s child msg ->w2n bs<=w2n(Yv account) ->w2n bs<=w2n(Yv storage) ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->Yge s child ->
exists raised finish hp acc,(raised=true ->Ybh s child 64<3000) /\Yee finish bs pl rows n bo arr tx log builder msg fence first /\YeH finish hp child acc storage /\Ybf finish child msg /\YcR finish bs pl rows n bo arr tx log builder msg fence first /\YAL raised s finish t(ValWord child) /\FLOOKUP(globals finish)journal_key=FLOOKUP(globals s)journal_key /\YD finish child /\memaddrs finish=memaddrs s /\be finish=be s /\(raised=false ->(Yge finish child /\Yj finish child 16=Yj s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yj finish rec 16=Yj s rec 16)) /\Yj finish msg 32=Yj s msg 32 /\dispatch_startup_fields s finish child msg /\(Yj finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run BoundTarget Operand Stack.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YeCK s t(ValWord child)(proj1 M)Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s,hp0,account;split;[discriminate|];split;[exact Ix|];split;[exact Rows|split;[exact Links|]];split;[exact Group|split;[exact Skip|split;[reflexivity|split;[exact(proj1(proj2 Layout))|split;[reflexivity|split;[reflexivity|]]]]]].
intros _;split;[exact(conj Stack(conj eq_refl(fun _ C _ _=>conj C eq_refl)))|split;[reflexivity|split;[|right;reflexivity]]];destruct Inputs as(ptr & _ & _ & To & _ & Code & Flag & _);exact(conj Link(conj Flag(or_intror(eq_trans Code(eq_sym To))))). }

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yaj dispatch child 112 msg)by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfK dispatch msg bs)by(change(YfK(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcR dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg);unfold Yc8,Yj in *;now rewrite Mem,Gl. }
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At))as From.
assert(Rd:YeH depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(Ym7 s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit)))as Id.
pose proof(lookup_handles_data depth dispatch bs pl rows n bo arr tx log builder msg fence first Id(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ie.
destruct(Yi9G input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ie Ge Order Floor Ord hp0 account storage(Yh5 depth dispatch _ _ _ _ Frame Rd)(Ym7 depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate & z & hp1 & Gate & Body & Same & G & Ig & Pair & WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yam _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(Yn _ _ _ _ _ _ Child From)as Active.
destruct(Yi9y input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P Time Edispatch Cells(proj2 LinkE)Egate Rec G Ig Order Floor Pair WarmLinks LA LB Ord Body)as(Iz & top & acc & Rz & Lz).
assert(HandleG:Yc8 gate child msg).
{ exists(Y8(memory gate)child 168);split;[exact Egate|split;[apply Ybo|rewrite(proj1 WarmLinks);apply Ybo]]. }
pose proof(YfNu input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Active Gate U P Time Edispatch Cells Rec(proj2 LinkE)G Order Floor(fun _=>HandleG)Body)as Gz.
assert(Fz:Yl finish=Yl z)by(now rewrite End,Same).
assert(J:FLOOKUP(globals finish)journal_key=FLOOKUP(globals depth)journal_key).
{ apply(Yaq1 depth finish child msg te _ Md Ev Rec Cells K Sized Te Zero PrepRun);destruct raised;reflexivity. }
pose proof(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GEv.
assert(Fields:raised=false ->(Yge finish child /\Yj finish child 16=Yj s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yj finish rec 16=Yj s rec 16)) /\Yj finish msg 32=Yj s msg 32 /\dispatch_startup_fields s finish child msg /\(Yj finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
{ intros ->;split.
2:{ assert(O:Yf0 dispatch(child+n2w 112)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
split.
{ pose proof(Yhfp input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as R32.
change(Yj(Yl finish)msg 32=Yj s msg 32);rewrite End;change(Yj ended msg 32=Yj s msg 32);rewrite R32.
change(Yj(Yl dispatch)msg 32=Yj s msg 32);rewrite Frame;unfold Yj;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem). }
destruct(Yd0W input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk & Transfer & Code).
assert(Oe:Yj dispatch msg 104=Word operand).
{ change(Yj(Yl dispatch)msg 104=Word operand);rewrite Frame;change(Yj depth msg 104=Word operand);unfold Yj;rewrite Mem;exact Operand. }
pose proof(Yd0V input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as WordOr.
split.
2:{ change(Yj(Yl finish)msg 168=Word(n2w 1) \/memory(Yl finish)operand=memory s operand);rewrite End;destruct WordOr as[Flag|Held];[now left|right];change(memory ended operand=memory s operand);rewrite Held;change(memory(Yl dispatch)operand=memory s operand);rewrite Frame;change(memory depth operand=memory s operand);now rewrite Mem. }
destruct InputsE as(ptr & _ & _ & To & _ & CodeAddr & Flag & _).
assert(Target:Yj dispatch msg 24=Yj s msg 24)by(change(Yj(Yl dispatch)msg 24=Yj s msg 24);rewrite Frame;change(Yj depth msg 24=Yj s msg 24);unfold Yj;now rewrite Mem).
change(dispatch_startup_fields s(Yl finish)child msg);rewrite End;change(dispatch_startup_fields s ended child msg).
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|destruct Code as[Disabled|NoChange];[now left|right;congruence]]]. }
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:Yf0 dispatch(child+n2w j)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YfcI input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }
split.
2:{ split;[exact(Words 16 ltac:(cbn;auto))|].
intros rec Cur Low Gap;split.
{ pose proof(YbD _ _(@Yms _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GC;rewrite GC,Gl;exact Cur. }
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;apply Yq;pose proof(w2n_lt child);lia).
assert(O:Yf0 dispatch y)by(exact(YbKO start s depth dispatch lower child rec y M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At Cur ltac:(lia))).
pose proof(YfcH input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
change(memory(Yl finish)y=memory s y);rewrite End;change(memory ended y=memory s y);rewrite Held.
change(memory(Yl dispatch)y=memory s y);rewrite Frame;exact(f_equal(fun m=>m y)Mem). }
destruct Stack as(base & h & cap & fp & sp & Ptr & Ht & Cap & Size & Limit & Low & Fits & Sp & Fp & Floor0 & Ordered & Upper).
assert(O:YdS(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdH8 depth finish rv _(proj1 Md)O PrepRun)as(f & p & FpEnd & Sz & Both).
pose proof(YbD _ _(@Yms _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as <-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists raised,finish,top,acc;split.
{ intros Raised;subst raised.
assert(Orders:forall j,List.In j[64;192] ->Yf0 dispatch(child+n2w j)%w).
{ intros j slot;apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct slot as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yhfo input ctxt s0 k sys dispatch ended true val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
change(Ybh dispatch child 64<3000)in Result;unfold Ybh,Yj;rewrite <-In;exact Result. }
split;[exact(lookup_handles_data z finish bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Fz)(f_equal(@memaddrs _ _)Fz)(f_equal(@be _ _)Fz))|];split;[exact(Yh5 z finish _ _ _ _ Fz Rz)|split;[exact(Ym7 z finish _ _(f_equal(@memory _ _)Fz)Lz)|]];split;[change(YcR(Yl finish)bs pl rows n bo arr tx log builder msg fence first);now rewrite Fz|split;[exact Exit|split;[now rewrite J,Gl|split;[unfold YD;now rewrite GEv|]]]].
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF & _ & ByteF & _);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End QdtJ.

Module QdtK.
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




Import Qaiz.

Import Qiy QiN QaA1.
Import QaFe QTv Qi9.


Import Qun QBa QbV QfD QvX.
Import Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import Qs9 Qq1.
Import Qaj Qam.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QhG QKw QcW Qab.
Import QLG.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import Qmn QacA.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF.
Import QHM QHN.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qaw.
Import Qajz Qj6 QtS Qpp.
Import Qai QbG Qag6 Qdd Qdw Qcv.
Import QbfI Qb1 QaL Qyc QOk.
Import QaN Qcl QaB Qe7 QaM QVs QA5 QQ8 Qaz0 QatK QhJ Qci Qaa.
Import Qad Qbl Qae QzA QaA Qbg QAf QbB QaE.
Import Qft QaJ QY3 Qap QDD Qfc QZ QgB QhL.
Import QoL Qcf QcK QiX Qj4.
Theorem YjcN input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Ya0 s child rec /\Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Yasz start s(proj1 M)Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(Ybiz start s lower M B U P Site Time)as(m & W & Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(YX9 op z ret Run)as Tick;pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeD input ctxt s0 k QG.entry_call YfI op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:YaHh op)by(exists fp,sp;auto 7).
destruct(YaPM op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(YeD input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YFz op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybo op msg 120)Run)as Len.
pose proof(YFR op z _ Mo Arena Run Logic.I)as Az.
destruct(YSh op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybo op msg 120)Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & Height);rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|change(Yj(Yl s)c 16=panSem.Word(n2w 0));now rewrite End].
change(Ya0(Yl s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(Ybd z);unfold Ybd in *;rewrite <-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.
End QdtK.

Module QdtL.
Import QVs.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QagH QjD QaoW QY3 Qcl QjN Q9k QeG Q2l QaI.
Import Qbq QfF Qap Qm3 Qel Qb1 QbF Qdu Qbo Qah QaE.
Import QdX Qa7.
Lemma YiEF {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
Yj t ev 16=Yj s ev 16.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->Y9F t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(YaPj s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep 16 ltac:(cbn;auto)))).
Qed.
End QdtL.

Module Qcaj.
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

Import QdX QhH QzF QaE.
Import Qcf QdtL.
Lemma YcoM {F}(s t:state 64 F)ev:Yx t=Yx s ->Yj t ev 16=Yj s ev 16.
Proof. intro E;unfold Yj;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem YdOA {F}(s t:state 64 F)ev rec ret:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->YjC s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t ev 16=Yj s ev 16.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:Yj before ev 16=Yj s ev 16 /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(YcoM s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)(YadW s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YhF s st ev rec Same Live)as(V & R & B & P).
pose proof(YiEF st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YUx st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(YcoM u before ev(f_equal(@Yx F)Res)),Height;exact(YcoM s st ev Same)|change(FLOOKUP(globals(Yl before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(YcoM last t ev End),<-H.
destruct(YIT _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold Yj;[now rewrite Same|apply Safe].
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qcaj.

Module QdtM.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qa2 Qab QaE.
Import QaoM Qbg.
Import QagH.
Import QaqO.
Import QM3 Qapb QdX Qcf.
Import QdtD QdtG QgW Qcj QsA QD8 QaG Qar.
Import QdtH QdtI QyH Qgf.
Import QdtJ QdtK Qcaj.
Import QcgW.
Import Qbh.
Theorem YjHC input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
YeH s floor child account storage ->Ybf s child msg ->w2n bs<=w2n(Yv account) ->w2n bs<=w2n(Yv storage) ->
Ya s(strlit "msg")msg ->evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->
((exists hp acc,Ybh s child 64<3000 /\Yee t bs pl rows n bo arr tx log builder msg fence first /\YeH t hp child acc storage /\Ybf t child msg /\YcR t bs pl rows n bo arr tx log builder msg fence first) \/exists post hp acc,Yee post bs pl rows n bo arr tx log builder msg fence first /\YeH post hp child acc storage /\Ybf post child msg /\reached Yax s prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YD post child /\(Yge post child /\Yj post child 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) /\Yj post rec 16=Word(n2w 0))) /\Yj post msg 32=Yj s msg 32 /\dispatch_startup_fields s post child msg /\(Yj post msg 168=Word(n2w 1) \/memory post operand=memory s operand) /\YcR post bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Msg Run Target Operand.
assert(AtPrep:reached QG.entry_call start preparation s).
{ eapply reached_child;[eapply reached_child;[exact(Yn _ _ _ _ _ _ Sys Child)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(U0:YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P0:YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
assert(Ts:lower<=clock s)by(pose proof(YaN _ _ _ _ Child);pose proof(evaluate_clock _ _ _ _ Run);rewrite Run in *;cbn[snd]in *;lia).
destruct(YjcN input ctxt s0 k lower s D U0 P0 AtPrep Ts)as(c & rec & _ & LowRec & GapRec & (A & CurRec & _ & Stack) & Zero).
pose proof(proj1(proj2 Layout))as V;unfold YD in A,V;rewrite V in A;injection A as <-.
destruct(YjHD input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage D Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run Target Operand Stack)as(raised & finish & hpf & acc & Rejected & Ifin & Rf & Lf & G & Exit & J & Ev & Df & Bf & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root.
destruct raised.
- left;destruct Exit as(h & last & At & Frame & Handler & End & Names & Snap).
assert(Eh:YD h child)by(change(YD(Yl h)child);now rewrite Frame).
assert(Gh:YcR h bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl h)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;rewrite Names;exact Msg).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Child At))as Tc;rewrite Handler in Tc;cbn[snd]in Tc;pose proof(evaluate_clock _ _ _ _ Handler)as Th.
pose proof(YeIK start h last lower child bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first) (ValWord child)M(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler)as Final.
destruct(YjDv start h last lower child bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first) (ValWord child)pl rows n bo arr log builder hpf acc storage M(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler(fun _ _ I=>I) (Yh5 finish h _ _ _ _ Frame Rf)(Ym7 finish h _ _(f_equal(@memory _ _)Frame)Lf))as(hp & Rz & Lz).
pose proof(lookup_handles_data finish h bs pl rows n bo arr tx log builder msg fence first Ifin(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ih.
pose proof(YjDw start h last lower child bs pl rows n bo arr tx log builder msg fence first(ValWord child)M(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J)Ih Gh Handler)as Il.
exists hp,acc;split;[exact(Rejected eq_refl)|];split;[exact(lookup_handles_data last t bs pl rows n bo arr tx log builder msg fence first Il(f_equal(@Yx _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End))|];split;[exact(Yh5 last t _ _ _ _ End Rz)|split;[exact(Ym7 last t _ _(f_equal(@memory _ _)End)Lz)|]].
change(YcR(Yl t)bs pl rows n bo arr tx log builder msg fence first);now rewrite End.
- right;destruct Exit as(post & At & Eq & Tail);exists post,hpf,acc;split;[eapply(lookup_handles_data finish);[exact Ifin|exact Eq|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)]|];split;[apply(child_rows_data finish post);[exact(f_equal fst Eq)|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Rf]|split;[exact(Ym7 finish post _ _(f_equal fst Eq)Lf)|]];split;[exact At|split;[exact Tail|split]].
+ unfold YD;rewrite(f_equal snd Eq:globals post=globals finish);exact Ev.
+ split.
{ destruct(proj1(Fields eq_refl))as(Ps & Hs & Keep).
split;[exact(YaJm finish post child Eq Ps)|split;[rewrite(YcoM finish post child Eq),Hs;exact Zero|]].
destruct(Yga0 input ctxt s0 k s D AtPrep)as(saved & Current & Tag);rewrite CurRec in Current;injection Current as <-.
destruct(Keep rec CurRec LowRec GapRec)as(Cf & Tf);exists rec;unfold Yj in *;rewrite(f_equal fst Eq:memory post=memory finish),(f_equal snd Eq:globals post=globals finish);exact(conj Cf(eq_trans Tf Tag)). }
split;[exact(eq_trans(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Eq)) (proj1(proj2(Fields eq_refl))))|].
destruct(proj2(proj2(Fields eq_refl)))as(F & Choice);split.
* unfold dispatch_startup_fields,Yj in *;rewrite(f_equal fst Eq:memory post=memory finish);exact F.
* split;[unfold Yj in *;rewrite(f_equal fst Eq:memory post=memory finish);exact Choice|].
apply(Ya6W finish post bs pl rows n bo arr tx log builder msg fence first _(fun _ _ H=>H)G Eq).
-- rewrite Df,(proj2(path_mapped _ _ _ _ M Root)),(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)));reflexivity.
-- rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End QdtM.

Module QcZD.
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
Import Qcl QfD QbU Qak QY QN QT.
Open Scope N_scope.
Import QhL.
Local Opaque evaluate Yi.
Lemma YlcH(dst:word 64) (w:word_lab 64)dm m m':
mem_stores dst[w]dm m=Some m' ->m' dst=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[|discriminate].
intros[= <-];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YlcG(dst:word 64) (w:word_lab 64)dm m m':
mem_stores dst[w]dm m=Some m' ->dm dst.
Proof. cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[intros;assumption|discriminate]. Qed.
Lemma YlfB {F} (s t:state 64 F)rec:
code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Ye9j,s)=(None,t) ->
memaddrs s(rec+n2w 24)%w /\ exists w,Yj t rec 24=panSem.Word w /\FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Ytn)in E.
cbn[Ytn evaluate_body]in E.
match type of E with context[eval ?u(Yfl _ _)]=>rewrite(Ydy u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as <-.
split;[exact(YlcG _ _ _ _ _ Store)|].
destruct atom as[w];exists w;split;[|exact V].
change(m(rec+n2w 24)%w=panSem.Word w).
exact(YlcH _ _ _ _ _ Store).
Qed.

Import QaB QZ Qbu Qci QaM QaQ Qag.
Theorem Ylfr {F} (s u:state 64 F)rec:
code s=Yi -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ylj "frame_start")Ycq u prepared s ->
memaddrs s(rec+n2w 24)%w /\ exists w,Yj u rec 24=panSem.Word w /\ FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur Path;destruct(YfW _ _ _ _ _ Path)as(t & E & Data).
destruct(YlfB _ _ _ C Cur E)as(Dom & w & At & Key);split;[exact Dom|].
pose proof(f_equal fst Data:memory t=memory u)as Mt.
pose proof(f_equal snd Data:globals t=globals u)as Gt.
exists w;split.
- exact(eq_trans(eq_sym(f_equal(fun m=>m(rec+n2w 24)%w)Mt))At).
- exact(eq_trans(eq_sym(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))Key).
Qed.
End QcZD.

Module QdtN.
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

Import QhH Qa7V Qa3Y QaK QaUY Qbtx QeG QdW.
Import QcZD QhL Qci QaM QaB Qcl QaQ Qbu QbJF QbkR Qqe QiR Qdu.
Import alignment.
Lemma Ylfx {F}(s u:state 64 F)rec:
code s=Yi -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ylj "frame_start")Ycq u prepared s ->
Yj u rec 16=Yj s rec 16.
Proof.
intros C Cur Path;destruct(YfW _ _ _ _ _ Path)as(t & E & Data).
destruct(YSD _ _ _ C Cur E)as(_ & W).
unfold Yj;pose proof(f_equal fst Data:memory t=memory u)as Mt;rewrite <-Mt.
apply W;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate.
Qed.
Lemma YjDH {F}(s:state 64 F)child rec:
mapped s ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
memaddrs s(rec+n2w 24)%w ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yj s rec 16=panSem.Word(n2w 0) ->YbIO s rec ->Yazf s.
Proof.
intros M Fr Low Gap Dom Cur Kind(w & At & Key).
assert(Al:aligned 3(rec+n2w 24)%w=true)by(apply Yb3p;rewrite <-(proj2 M);exact Dom).
apply aligned_iff in Al;change(w2n(rec+n2w 24)%w mod 8=0)in Al;rewrite Yq in Al by(pose proof(w2n_lt child);lia).
assert(FrR:YG rec).
{ destruct Fr as(Base & Top & Alg);unfold YG;split;[exact Low|split;[lia|]];apply aligned_iff;change(w2n rec mod 8=0);lia. }
pose proof(YNt s _ _ _(Ydy s _ rec 16 Cur) (Yca s rec 16 M FrR ltac:(lia)eq_refl)Kind)as K.
change(eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)))in K.
split;[unfold Yky;cbn[eval];rewrite K;reflexivity|right;exists w;split;[exact(YNt s _ _ _(Ydy s _ rec 24 Cur)Dom At)|exact Key]].
Qed.
End QdtN.

Module Qctt.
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

Import QdX QhH QzF QaE.
Import Qcf QhL Qcl Qci Qbu QaQ QaM QaB.
Import Qcaj.
Lemma Ye9i {F}(s u:state 64 F)ev rec:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ylj "frame_start")Ycq u prepared s ->Yj u ev 16=Yj s ev 16.
Proof.
intros C Fr Gap R Path;destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD s last rec C R Snap)as(_ & Keep);rewrite(YcoM last u ev(eq_sym Same));unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qctt.

Module QcZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QcGQ Qdm Qb2 QjN QgW Qcj QY QT QU QsA Qdh Q9k Qck Qan QZ QbF Qap Qbg QaE Qaj QaN QdtM QjD QbK Q2l QdN QaM QyH QQ QaQ QcD0 Qa6 QVs Qgf Qab Qai Qv8 Qcrl QbJF Qcaj Qcf QeG Qaf QJ QaW Qac Qag Qlg Qqe Qcl Qft Qaa QaG QN Qaqm QcZD QY3 QdtN Qapd Qctt Qa1O QaoW QG Qbh QgS QbJ QhH Qad QeC Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yfuq input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->lower<=clock first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\YEB first bo arr(n2w 0) /\forall fin result,
evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return result),fin) ->lower<=clock fin ->
exists after last frame msg before returned out tx log builder fence first_tab,
(Yah bs tx /\w2n YF<=w2n bs) /\reached(Yh guestFn_process_unchecked_system_transaction)first Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(exists launch en mid rv head done_ ret ptr,
reached Yax after Ycq launch /\sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\
YcR launch bs pl rows n bo arr tx log builder msg fence first_tab /\Yj launch frame 112=Word msg /\Yj launch msg 136=Word(n2w 0) /\
(Yj launch msg 168=Word(n2w 1) \/Yj launch msg 104=Word ptr) /\
reached Ycq launch(Yh guestFn_frame_start)en /\evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycq launch driver head /\Yl head=Yl mid /\evaluate(driver,head)=(Some(panSem.Return ret),done_) /\Yl last=Yl done_ /\(exists fee n,(fee=0 \/fee=100 \/fee=3000) /\spendable head frame+fee<=30000000 /\Yys 1 head=Some n /\n+fee<=30000002) /\
Yee head bs pl rows n bo arr tx log builder msg fence first_tab /\(exists rec acc store,YG frame /\scratchStart<=w2n rec /\w2n rec+104<=w2n frame /\Ya0 head frame rec /\YcZ head bs pl rows n bo arr tx log builder msg fence first_tab frame acc store) /\Yj head frame 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\YbIO head rec) /\Yazf head /\Yj head frame 112=Word msg /\Yj head msg 32=Word ptr /\Yjvg head bs pl rows n bo arr tx log builder msg fence first_tab) /\
reached(Yh guestFn_process_unchecked_system_transaction)first YeX before /\Ya before(strlit "out")out /\Yl before=Yl returned.
Proof.
intros D start At Entry Frame Cut U P.
destruct(Yeco input ctxt s0 k b first lower D At Entry Frame Cut U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret SysRun Ord.
destruct(Rows fin ret SysRun Ord)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & operand & InitialGas & (rc0 & fee & Fee & Credit) & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first_tab & G & Ix & hp0 & other & Hp & Linked & Links & (a & btab & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
assert(Tm:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,first))))by(rewrite SysRun;cbn;lia).
pose proof(Yn _ _ _ _ _ _ At Entry)as B.
exists after,last,frame,msg,before,returned,out,tx,log,builder,fence,first_tab;split;[exact(conj Order Floor)|];split;[exact Site|split;[exact Run|split;[|exact Inc]]].
destruct(YjHC input ctxt s0 k first after last lower frame msg te bs pl rows n bo arr tx log builder fence first_tab operand hp0 a btab D B Site U P Tm Layout Link Empty Inputs Ix G Order Floor Handle Both Links LA LB Name Run Target CodeAtOpen)as[(hp & acc & Insufficient & Il & Rf & Lf & Early)|(post & hpost & acc & Ip & Rpost & Lpost & Ready & Done & Ev & (Placed & PostHeight & saved & SavedCur & SavedKind) & Recipient32 & Fields & PostWord & Group)];[unfold Ybh in Insufficient;rewrite InitialGas in Insufficient;vm_compute in Insufficient;discriminate|].
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & launch_exit & Path & Go & _ & End).
destruct(Yjy _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
assert(U':YC QG.entry_call start(lower+1))by(intros p aa f args body ls sh Pair R Here Enter T Aren;exact(U p aa f args body ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag aa sp fp R T;exact(P tag aa sp fp R ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ B Site)as Ra.
pose proof(Yn _ _ _ _ _ _ Ra Ready)as Rp;pose proof(Yn _ _ _ _ _ _ Ra Go)as Ru.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Site Go))as Tu;rewrite End in Tu;cbn[snd]in Tu.
pose proof(evaluate_clock _ _ _ _ End)as Tu0;pose proof(YaH _ _ _ _(YZY _ _ _ _ _ Path _ _(reached_root prepared post)))as Tp.
destruct(YlfA input ctxt s0 k lower post u bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Rp ltac:(lia)Path Group)as(Gl & Gu).
assert(Eu:YD u frame)by(unfold YD;now rewrite Gl).
destruct(YUF input ctxt s0 k lower u frame D U' P' Ru ltac:(lia)Eu)as(rec & Fr & Cur & Low & Gap).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mstart:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
destruct(Ylfu post u bs pl rows n bo arr tx log builder msg fence first_tab frame hpost acc btab rec(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ Group)Rpost Lpost ltac:(now rewrite(proj2(path_mapped _ _ _ _ Mstart Ru)),(proj2(path_mapped _ _ _ _ Mstart Rp)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp);reflexivity) (YN _ _ Cs _ _ Rp)Gl Cur Fr Low Gap Path)as(hu & RuRows & Lu).
destruct(YlfH after post u frame msg rec(YN _ _ Cs _ _ Rp)Gl Fr Cur Low Gap(proj1 Empty)Path Fields)as(L & F & A).
destruct Inputs as(ptr & Base & Fit & To & Target32 & CodeAt & _);rewrite CodeAt in CodeAtOpen;injection CodeAtOpen as <-.
destruct(YbtJ input ctxt s0 k lower u launch_exit frame bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Ru ltac:(lia)Eu Gu End)
as(en & mid & rv & head & done_ & result & StartAt & EntryFrame & Started & Head & HeadFrame & Drive & ExitFrame & StartTables).
assert(Choice:Yj u msg 168=Word(n2w 1) \/Yj u msg 104=Word ptr)by(now rewrite To in A).
exists u,en,mid,rv,head,done_,result,ptr;split;[exact Go|split;[exact Base|split;[exact Fit|split;[exact Gu|split;[exact L|split;[exact F|split;[exact Choice|split;[exact StartAt|split;[exact Started|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[exact(eq_trans Final ExitFrame)|]]]]]]]]]]]]].
pose proof(w2n_lt frame)as Fr64.
pose proof(Yg8I post u rec(YN _ _ Cs _ _ Rp)Gl Cur Low ltac:(lia)Path)as HeapWord.
assert(Try:Yj u msg 168=Word(n2w 1) \/YPk u ptr).
{ destruct PostWord as[Off|Preserved].
- left;unfold Yj;rewrite HeapWord;[exact Off|rewrite Yq;pose proof(proj1 Empty);change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia].
- right;apply(Test Ycq u Ru);rewrite HeapWord;[exact Preserved|].
pose proof Gu as(hp & old & fresh & warm & _ & _ & Hi & Bf & Tf & Mf & Top & Hfirst & _);change(w2n Yy)with scratchStart in Hi;lia. }
assert(Q:YjC u frame).
{ destruct Choice as[Disabled|Address].
- destruct(Yj u msg 104)as[code]eqn:Code;exists msg,code;auto 8.
- exists msg,ptr;split;[exact L|split;[exact F|split;[exact Address|destruct Try;auto]]]. }
assert(EmptyPost:Ybd post)by exact(YeD input ctxt s0 k _ _ post(strlit "evm_empty")D Rp ltac:(cbn;auto)).
assert(Cpost:FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gl.
destruct(Credit post(Yn _ _ _ _ _ _ Site Ready))as(RootCredit & Balance).
pose proof(proj1(proj2 RootCredit))as Cr;rewrite Cpost in Cr;injection Cr as <-.
pose proof(YeD input ctxt s0 k _ _ u(strlit "evm_empty")D Ru ltac:(cbn;auto))as EmptyU.
destruct(YdNc post u en mid head frame rec rv fee(path_mapped _ _ _ _ Mstart Rp)EmptyU(path_mapped _ _ _ _ Mstart Ru)Fr Gap RootCredit Balance Path Q EntryFrame Started HeadFrame)as(_ & Budget & v & Meter & Max).
split;[exists fee,v;exact(conj Fee(conj Budget(conj Meter Max)))|].
pose proof(YdYd post u frame rec(YN _ _ Cs _ _ Rp)Fr Gap(conj Ev(conj Cpost(conj EmptyPost Placed)))Path)as StackU.
assert(Map:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite EntryFrame;exact(path_mapped _ _ _ _ Map Ru)).
assert(Se:Ya0 en frame rec)by(change(Ya0(Yl en)frame rec);now rewrite EntryFrame).
assert(Qe:YjC en frame)by(change(YjC(Yl en)frame);now rewrite EntryFrame).
pose proof(Yb7v en mid frame rec rv Me Fr Gap Se Qe Started)as Sm.
assert(Sh:Ya0 head frame rec)by(change(Ya0(Yl head)frame rec);now rewrite HeadFrame).
assert(Ge:YcR en bs pl rows n bo arr tx log builder msg fence first_tab)by(change(YcR(Yl en)bs pl rows n bo arr tx log builder msg fence first_tab);now rewrite EntryFrame).
pose proof Group as(hp & _ & _ & _ & HpostIx & Al & Hi & _).
assert(Pu:Yo u hp)by(unfold Yo;rewrite Gl;exact HpostIx).
destruct(YdGJ post u bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ip Group HpostIx Pu Al(conj(N.le_refl _)Hi)ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite(proj2(path_mapped _ _ _ _ Map Ru)),(proj2(path_mapped _ _ _ _ Map Rp)))ltac:(now rewrite(Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp))ltac:(intros addr Lb _;apply HeapWord;change(w2n hp<=scratchStart)in Hi;lia))as(_ & Iu).
pose proof(lookup_handles_data u en bs pl rows n bo arr tx log builder msg fence first_tab Iu(f_equal(@Yx _)EntryFrame)(f_equal(@memaddrs _ _)EntryFrame)(f_equal(@be _ _)EntryFrame))as Ie.
pose proof(Ye9i post u frame rec(YN _ _ Cs _ _ Rp)Fr Gap Cpost Path)as SnapHeight.
assert(StartHeight:Yj en frame 16=Word(n2w 0))by(change(Yj(Yl en)frame 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans SnapHeight PostHeight)).
pose proof(YdOA en mid frame rec rv Me Fr Gap Se Qe Started)as MidHeight.
assert(HeadHeight:Yj head frame 16=Word(n2w 0))by(change(Yj(Yl head)frame 16=Word(n2w 0));rewrite HeadFrame;exact(eq_trans MidHeight StartHeight)).
destruct Se as(Een & Cen & Ben & Pen).
destruct(Ykoe en mid bs pl rows n bo arr tx log builder msg fence first_tab frame hu acc btab rec rv(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ Ge) (Yh5 u en _ _ _ _ EntryFrame RuRows)(Ym7 u en _ _(f_equal(@memory _ _)EntryFrame)Lu)Me Ben Een Cen Fr Low Gap Qe Started)as(hm & Rmid & Lmid).
destruct(Yag8 en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started)as(Keys & Keep).
assert(Pen0:Yo en hp)by(change(Yo(Yl en)hp);now rewrite EntryFrame).
assert(Pm:Yo mid hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact Pen0).
pose proof(evaluate_invariants _ _ _ _ Started)as(Dom & _ & Byte & _).
destruct(YdGJ en mid bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ie Ge Pen0 Pm Al(conj(N.le_refl _)Hi) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte)as(_ & Im).
{ intros addr H _;pose proof(proj1 Fr)as BaseFr;pose proof(proj1(proj2 Fr))as EndFr;change(w2n frame+280<=2965299200)in EndFr;change(w2n hp<=scratchStart)in Hi;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
split;[exact(lookup_handles_data mid head bs pl rows n bo arr tx log builder msg fence first_tab Im(f_equal(@Yx _)HeadFrame)(f_equal(@memaddrs _ _)HeadFrame)(f_equal(@be _ _)HeadFrame))|].
split.
{ exists rec,acc,btab;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Sh|]]]].
split;[exact(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _(StartTables Q))|split;[exists hm;exact(Yh5 mid head _ _ _ _ HeadFrame Rmid)|exact(Ym7 mid head _ _(f_equal(@memory _ _)HeadFrame)Lmid)]]. }
split;[exact HeadHeight|].
destruct(Ylfr post u rec(YN _ _ Cs _ _ Rp)Cpost Path)as(D24 & Ju).
assert(Jh:YbIO head rec).
{
assert(Je:YbIO en rec)by(change(YbIO(Yl en)rec);now rewrite EntryFrame).
pose proof(Ykoi en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started Je)as Jm.
change(YbIO(Yl head)rec);now rewrite HeadFrame. }
split;[exists rec;exact(conj(proj1(proj2 Sh))Jh)|split].
{ rewrite Cpost in SavedCur;injection SavedCur as <-.
pose proof(Ylfx post u rec(YN _ _ Cs _ _ Rp)Cpost Path)as Ku.
assert(Ke:Yj en rec 16=Word(n2w 0))by(change(Yj(Yl en)rec 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans Ku SavedKind)).
assert(Km:Yj mid rec 16=Word(n2w 0)).
{ unfold Yj in *;rewrite Keep;[exact Ke|].
pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top.
split;[intros i Mem|];intro Bad;apply(f_equal w2n)in Bad.
- assert(i<=192)by(repeat destruct Mem as[<-|Mem];try contradiction;lia);rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mh:mapped head)by(change(mapped(Yl head));rewrite HeadFrame;exact(YP _ _ _ _ Started Me)).
apply(YjDH head frame rec Mh Fr Low Gap).
- rewrite(proj2 Mh),<-(proj2(path_mapped _ _ _ _ Map Rp));exact D24.
- exact(proj1(proj2 Sh)).
- change(Yj(Yl head)rec 16=Word(n2w 0));now rewrite HeadFrame.
- exact Jh. }
assert(TopFrame:w2n frame+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(MsgBound:w2n msg+176<=scratchStart).
{ destruct Group as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & Fm & Ft & _).
change(w2n hh<=scratchStart)in Limit;lia. }
assert(A32:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;change scratchStart with 2952790016 in MsgBound;change(dimword 64)with 18446744073709551616;lia).
assert(B32:Yj u msg 32=Word ptr)by(unfold Yj;rewrite HeapWord by lia;exact(eq_trans Recipient32 Target32)).
assert(Two:Yj head frame 112=Word msg /\Yj head msg 32=Word ptr).
{ change(Yj(Yl head)frame 112=Word msg /\Yj(Yl head)msg 32=Word ptr);rewrite HeadFrame;change(Yj mid frame 112=Word msg /\Yj mid msg 32=Word ptr).
assert(LiveEn:Yj en frame 112=Word msg /\Yj en msg 32=Word ptr)by(change(Yj(Yl en)frame 112=Word msg /\Yj(Yl en)msg 32=Word ptr);rewrite EntryFrame;exact(conj L B32)).
unfold Yj;rewrite !Keep;[exact LiveEn| |];split.
- intros i I Bad;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia).
apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Bad;assert(i<=192 /\ i<>112)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(proj1 Two)|split;[exact(proj2 Two)|]].
destruct Sh as(Eh & CurHead & Bh & Ph);exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]];exact(conj Eh(conj CurHead(conj Bh(conj Ph(StartTables Q))))).
Qed.
End QcZE.

Module QdtO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcZA QcZE QG Qb2 QaQ Qai Qac QJ Qaf Qaa QN QT Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhHY input ctxt s0 k b sys fin rv lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->exists head,reached body sys driver head /\YhHZ head bs.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(Yfuq input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo & arr & pl & rows & n & bs1 & (_ & B & _) & _ & Run).
assert(E:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite <-E,Bs in B;injection B as <-.
destruct(Run fin rv Exec Cut)
as(after & last & ev & msg & before & returned & out & tx & log & builder & fence & tab & (Order & Front) & Site & Child & Branch & Inc).
destruct Branch as(launch & en & mid & r & h & done_ & ret & target & Path & Base & End & _ & _ & _ & _ & _ & _ & Head & _ & _ & _ & _ & Ix & (rec & acc & store & Fr & Low & Gap & Stack & _) & Zero & _ & _ & Ptr & To & _).
exists h;split;[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Head))|].
pose proof Ix as(((hp & _ & _ & _ & _ & _ & Max & _ & _ & _ & Room & Tab & _) & _) & _).
assert(Fit:w2n msg+40<=scratchStart)by(change(w2n hp<=scratchStart)in Max;clear -Max Room Tab;lia).
exists ev,rec,msg,target,pl,rows,n,bo,arr,tx,log,builder,fence,tab.
refine(conj Fr(conj Low(conj Gap(conj Fit(conj Ptr(conj To(conj _(conj _(conj Order(conj Front(conj(conj Stack Ix)_))))))))))).
- change(2701131776<=w2n target)in Base;lia.
- lia.
- unfold Ybh;rewrite Zero;reflexivity.
Qed.
End QdtO.

Module QbS7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qig QcH QdtO Qj2 Q8L Qb2 Qas QY QT Qah QaE QQ QaQ Qab Qai Qth Qaf QJ Qcn Qac Qaa QaG QN Qaq QG QZd QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Definition YgYt {F}(head s:state 64 F)msg:=
(forall ev,YD s ev ->Yj s ev 112=panSem.Word msg) /\
Yj s msg 32=Yj head msg 32.

Theorem Yfuf input ctxt s0 k b sys fin rv lower bs head msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->
exists target,Yj head msg 32=panSem.Word target /\ w2n target+20<=w2n bs /\ w2n msg+40<=scratchStart.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut At Slot.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhHY input ctxt s0 k b sys fin rv lower bs D Beacon System Frame Bs U P Exec Cut)as(h & Reach & Data).
assert(h=head)by exact(YVj sys h head(YN _ _ C _ _(Yn _ _ _ _ _ _ Beacon System))Reach At);subst h.
destruct Data as(ev & rec & cm & target & pl & rows & n & bo & arr & tx & log & builder & fence & tab &
_ & _ & _ & Fit & Ptr & To & _ & End & _ & _ & (Stack & _) & _).
rewrite(Slot ev(proj1 Stack))in Ptr;injection Ptr as <-.
exists target;auto.
Qed.

Import HostMemory.
Section Root.
Variables head s:state 64 HostMemory.HostMemory.
Variables bs msg target:word 64.
Hypotheses(To:Yj head msg 32=panSem.Word target)(End:w2n target+20<=w2n bs)(Fit:w2n msg+40<=scratchStart).
Lemma YgYE tx:YgYt head s msg ->selfbalance_ready s bs tx.
Proof.
intros(Link & Same)ev A;exists msg,target;split;[exact Fit|split;[exact(Link ev A)|]].
split;[rewrite Same;exact To|now left].
Qed.






End Root.


 
Definition Yban(head x:state 64 HostMemory.HostMemory)msg:=
(exists ev,YD x ev /\Yj x ev 112<>panSem.Word msg) \/
Yj x msg 32<>Yj head msg 32.

Lemma YcEA(head x:state 64 HostMemory.HostMemory)msg:
~Yban head x msg ->YgYt head x msg.
Proof.
intros No;split.
- intros ev Active;apply NNPP;intro Bad;apply No;left;exists ev;auto.
- apply NNPP;intro Bad;apply No;now right.
Qed.
End QbS7.

Module Qctu.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Quw Qaf6 QbS7 QY QcD QaE Qnl QnD Qa9 QaG Qar QaO Qad Qbm Qng QaT Qcd.
Open Scope N_scope.

Definition YfgH {F}(s:state 64 F)tx:Prop:=
exists spec hp row,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
Yo s hp /\YaP s tx spec row /\Ybb s hp row /\
~Yd5 s(Yv row) /\~YCd s row.

Lemma YjIg {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
~YfO s tx ->YfgH s tx.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)Missing.
assert(Find:forall spec,(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) ->
~YfH s tx spec ->YfgH s tx).
{ intros spec Kind No.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & row & post & Eq & Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group row InRow))as Ready.
assert(Bad:~YCd s row).
{ intro Linked;apply No;exists hp,row;exact(conj Ptr(conj(proj2(proj1 Binding))(conj Ready Linked))). }
exists spec,hp,row;exact(conj Kind(conj Ptr(conj Binding(conj Ready(conj(fun E=>Bad(or_introl E))Bad))))). }
destruct(classic(YfH s tx(Build_record_table 24 52 56 32)))as[H|H].
- exact(Find _(or_intror eq_refl)(fun K=>Missing(conj H K))).
- exact(Find _(or_introl eq_refl)H).
Qed.

Lemma YgYJ(head s:state 64 HostMemory.HostMemory)ev msg bs dst:
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
~Yban head s msg ->YD s ev ->Yxz s ev msg bs.
Proof.
intros To End Same Active.
destruct(YcEA head s msg Same)as(Ptr & Field).
exists msg,dst;refine(conj(Ptr ev Active)(conj(eq_trans Field To)(conj _(or_introl eq_refl)))).
left;lia.
Qed.
End Qctu.

Module QaLQ.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Quw Qaf6 QbS7 QY QcD QaE Qnl QnD Qa9 QaG Qar QaO Qad Qbm Qng QaT Qcd.
Import Qctu QbW Qaq QeE QbE Qcy Qbj Qa1 QaQ Qa5.
Import Qag.
Open Scope N_scope.
Local Opaque evaluate.

Lemma Y3O {F}(x y:state 64 F)tx:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YfO x tx ->YfO y tx.
Proof.
intros D M B(St & Cr);split;[exact(YAf x y tx _ D M B St)|exact(YAf x y tx _ D M B Cr)].
Qed.

Definition Ybut {F}(x y:state 64 F)tx:Prop:=
exists spec hp row stop broken,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
Yo x hp /\Yj x tx(record_offset spec)=panSem.Word(Yv row) /\YaM x hp row /\
Yo y stop /\YaP y tx spec broken /\Ybb y stop broken /\
~Yd5 y(Yv broken) /\~YCd y broken /\
(Yj y tx(record_offset spec)<>Yj x tx(record_offset spec) \/
exists b len a,YV row b len /\YA b len a /\memory y a<>memory x a).

Lemma Yjwy {F}(x y:state 64 F)tx:
YfO x tx ->YfgH y tx ->memaddrs y=memaddrs x ->be y=be x ->Ybut x y tx.
Proof.
intros(St & Cr)(spec & stop & broken & Kind & End & Binding & Ready & Pop & Bad)Dom Byte.
assert(Old:YfH x tx spec)by(destruct Kind as[->| ->];assumption).
destruct Old as(hp & row & H & Slot & Tr).
exists spec,hp,row,stop,broken;repeat first[assumption|split].
apply NNPP;intro None;apply Bad.
assert(Still:YaM y hp row).
{ refine(Yed x y hp row Tr Dom Byte _).
intros b len a Seg Cell;apply NNPP;intro Diff;apply None;right;exists b,len,a;auto. }
assert(Same:Yj y tx(record_offset spec)=Yj x tx(record_offset spec))by(apply NNPP;intro Diff;apply None;now left).
rewrite Slot in Same.
pose proof(proj2(proj1 Binding))as Field;rewrite Same in Field;injection Field as Eq.
rewrite <-(Ya6 y hp stop row broken(proj1 Still)Ready Eq);exact(proj2 Still).
Qed.

Section Trace.
Context {F:Type}(head:state 64 F)(tx:word 64).
Definition Ygnd(Filter:state 64 F->state 64 F->Prop)cut(C G:state 64 F->Prop):Prop:=
exists x y,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
YfO(dec_clock x)tx /\~YfO y tx /\Ybut(dec_clock x)y tx /\Filter(dec_clock x)y.



End Trace.
End QaLQ.

Module QGw.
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
Import QaLQ Quw QY QaOF Qqa QZ Qac Qag QbW Qbf QaG QN Qaq Qar QaO Qad Qbm Qng QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




 
Definition Yfe {F}(s t:state 64 F)tx msg:Prop:=
Yj t msg 32=Yj s msg 32 /\(YfO s tx ->YfO t tx).

Lemma Ygn {F}(s u t:state 64 F)tx msg:
Yfe s u tx msg ->Yfe u t tx msg ->Yfe s t tx msg.
Proof. intros(A & B)(C & D);exact(conj(eq_trans C A)(fun H=>D(B H))). Qed.

Lemma Ygl {F}(s t:state 64 F)tx msg:
Yl t=Yl s ->Yfe s t tx msg.
Proof.
intros E;split;[exact(f_equal(fun x=>Yj x msg 32)E)|].
exact(Y3O s t tx(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Definition call_mark(spec:record_table):Prop:=
spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8.

Lemma YbVm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
Yj t msg 32=Yj s msg 32 ->
(forall spec,call_mark spec ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,Yo s hp ->
Yj s tx(record_offset spec)=Word(Yv r) ->YaM s hp r ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Yfe s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)Dom Byte Field Slots Keep.
assert(Pass:forall spec,call_mark spec ->YfH s tx spec ->YfH t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(Yed s t h r Tr Dom Byte(Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(Ya6 t h top r q(proj1 Post)Ready Same)as Id;subst q.
exists top,r;split;[exact Ptr|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 Post)))]. }
split;[exact Field|intros(A & B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.

Lemma Y9V {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yfe s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _)R Ptr Dom Byte Keep.
pose proof(Yc7 s hp h Ptr H)as Eq;subst h.
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Yc7 s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;apply Keep;lia.
Qed.
End QGw.

Module QaFT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import finite_map.
Import QbP QT Qhp QdK QQ QaS QhU Qad QatN Qae.
Open Scope N_scope.
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation append:=(Yh guestFn_log_append).
Theorem Y9r {F}(s t:state 64 F)b hp ret:
List.In b[emitter;append] ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros In M Ptr Al Limit E;pose proof ProofBatch0081.QatN.log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@Y5i(YaG(w2n hp))F b).
{ refine(Yp8 _(Ytr(w2n hp))_ _ _ Arena).
exact(YoB Yp4(@YtB(YaG(w2n hp))F)
(@YCI(YaG(w2n hp))(Ytr(w2n hp))F)ProofBatch0081.QatN.helpers YK9(YazF(w2n hp))). }
assert(Alignment:@Y5i YEs F b).
{ refine(Yp8 _ Y6U _ _ _ Arena).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)ProofBatch0081.QatN.helpers YK9 YaMd). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
exists top;auto.
Qed.
End QaFT.

Module QdtP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbOb QEY Qlb QlG QY QT Qah Qa4d QaEB QbaV Qax Qce QZ Qap QaE QQ QxN Qab Qf1 QfB Qaf Qao QJ QN Qa3 QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.

 
Lemma YizN input ctxt s0 k en ev hp q x args b ls rt y v a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->
Yiy en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->
lreach emitter en q x ->YJ q(strlit "log_append")args ->
QJ.entry_call x(strlit "log_append")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
memory y a=memory x a.
Proof.
intros D start M Enter Fr Ev H Hi Low Layout Trail Here E Ex.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ ProofBatch0082.Qa4d.mark Trail
ltac:(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity))as Sites.
rewrite ProofBatch0082.Qa4d.site_list in Sites;destruct Sites as[<-|[]].
pose proof(proj2 Here)as Arg;rewrite <-Arg in E;clear Arg Here args;assert(Here:YJ ProofBatch0082.QaEB.log_site(strlit "log_append")ProofBatch0082.QaEB.log_args)by(split;reflexivity).
pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QaEB.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QaEB.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QaEB.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YaNE input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:Yiy x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold YfF,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/w2n ev<=w2n p).
{ intros p[->| ->];[left;lia|right;rewrite Off;lia]. }
exact(proj2(YcfF(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)
Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
Qed.
End QdtP.

Module QaCL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QfI QdtP QEY QlG QT QacU QU Qa4d Qap QaE QbK Qqw QQ QxN Qab Qd7 Qao QJ Qag QaS Qis Qarc QN Qa3 QG Qad QbJG QcFz QcFA Qmt Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YJJ:=(Yh guestFn_emit_transfer_log).
Import finite_map.
Import lemmas.
Import Parameters.
Local Abbreviation append:=(Yh guestFn_log_append).
Import SourceSemantics.

Theorem YXr input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YJJ en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->
Yiy en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(YJJ,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decl start Map Root Fr Ev H Max Low Layout Run.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Sys:Yhq en(strlit "vm_system_address")).
{ apply(Yqg _ _ _ _ _ Root);change(Yhq s0(strlit "vm_system_address")).
exact(YZA _ guestAst _ s0 false ltac:(discriminate)Decl ProofBatch0082.Qa4d.system_word). }
assert(Floor:YaG(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(Yawx YJJ en P Same ProofBatch0081.Qarc.leaf ProofBatch0081.Qarc.allows _ _ YJJ(proj1 ProofBatch0081.Qarc.log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0063.Qis.YcYJ YJJ en P Same(proj1 M)q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(Yeql en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(fn & K & Eq);apply bool_decide_spec in Eq;subst fn.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
destruct(YcG x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 ProofBatch0081.Qarc.log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@YsA _ 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(Ya16 vs b ls rt(dec_clock x)y value L C Ex)).
+ refine(YclQ en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(YclQ en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:YclN q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(YcPb en x(w2n hp)q(proj1 M)Floor At))Mark)as(data & D & B & High).
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite ProofBatch0081.Qarc.Yckx in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter ProofBatch0081.Qarc.encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(YaSo(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yy);lia)Ex));left;lia.
+ exact(YizN input ctxt s0 k en ev hp q x args b ls rt y value a
Decl Map Root Fr Ev H Max Low Layout At Here Enter Ex).
Qed.
End QaCL.

Module Qbrp.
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
Import QGw QaFT QaCL QcA QY QT Qaov Qqa QZ Qap QaE QQ QxN Qab QJ Qbf QN Qaq Qar QG QaO Qad Qng QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition record_word {F}(s:state 64 F)tx msg(p:word 64):Prop:=
p=(msg+n2w 32)%w \/exists spec,call_mark spec /\
(p=(tx+n2w(record_offset spec))%w \/exists hp r base len,Yo s hp /\
Yj s tx(record_offset spec)=Word(Yv r) /\YaM s hp r /\
YV r base len /\YA base len p).

Lemma Ybxf {F}(s:state 64 F)tx msg hp:
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
forall p,record_word s tx msg p ->w2n p+8<=w2n hp.
Proof.
intros Hp Msg Tx p[->|(spec & Kind & [->|(h & r & base & len & H & Slot & Tr & Seg & Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Yc7 s hp h Hp H)as Eq;subst h.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str base len Seg)as(_ & _ & End).
unfold YA in Cell;lia.
Qed.

Lemma YaYT {F}(s t:state 64 F)tx msg hp stop:
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
Yfe s t tx msg.
Proof.
intros Hp Stop Le Dom Byte Keep.
assert(Pass:forall spec,call_mark spec ->YfH s tx spec ->YfH t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(Yc7 s hp h Hp H)as Eq;subst h.
exists stop,r;split;[exact Stop|split].
- unfold Yj;rewrite Keep;[exact Slot|right;exists spec;auto].
- apply(truncate_row_mono t hp stop r);[|exact Le].
apply(Yed s t hp r Tr Dom Byte).
intros base len p Seg Cell;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,r,base,len;auto 6. }
split;[apply Keep;now left|intros(A & B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.

Theorem YizY input ctxt s0 k en t ev tx msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->
YG ev ->YD en ev ->Yf4 en ->
(forall hp,Yo en hp ->w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
Yiy en ev(fun p=>record_word en tx msg p \/p=(ev+n2w 88)%w) ->
evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
Yf4 t /\Yfe en t tx msg.
Proof.
intros D start M Enter Fr Ev(hp & H & Lo & Max & Al)Fit Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Y9r en t _ hp ret(or_introl eq_refl)Me H Al Max Run)as(top & Stop & Align & Le & Limit).
split;[exists top;split;[exact Stop|split;[lia|auto]]|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YaYT en t tx msg hp top H Stop Le Dom Byte).
destruct(Fit hp H)as(Msg & Tx).
intros p Watch.
refine(YXr input ctxt s0 k en t ev hp ret p D M Enter Fr Ev H Max
(Ybxf en tx msg hp H Msg Tx p Watch)_ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto.
Qed.
End Qbrp.

Module QcZF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QGw Qbrp Qazm QbXy QY QT QU QuV QZ Qr3 Qj8 QdL QQ Qac QbW Qjo Qk2 QkQ QaG QN Qaq QwO Qar Ql2 QaO Qad Qbm QaT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Import SourceSemantics.
Local Opaque evaluate Yi.

 
Lemma YlFm {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall p,record_word s tx msg p ->Ya05 s bs tx msg old fresh warm p.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
p[->|(spec & Kind & [->|(h & r & b & len & Ptr & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YA;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q I))as Ready.
pose proof(Ya6 s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;refine(conj I(conj _(conj Seg Cell))).
right;right;exists(record_offset spec);split;[destruct Kind as[->| ->];cbn;tauto|exact Slot].
Qed.

Theorem Yft9 {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/YfM prior tab) ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Yfe w fin tx msg.
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv)Frame M Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yj in Tr;rewrite Mem in Tr.
destruct(YbOd w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:Ybb en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,Ya05 w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(YdRG w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(Yu7 en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold YS,YA in *;lia.
- apply(YF4 en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(YeZ _ r)Apart b len R)C)))). }
assert(Words:forall a,record_word w tx msg a ->memory fin a=memory w a).
{ intros a A;exact(Keep a(YlFm w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a A)). }
destruct Run as[Del|(value & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:Yo fin hp)by(unfold Yo;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(YaYT w fin tx msg hp hp H P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Words).
- destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(Yoy en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(YaYT w fin tx msg hp top H P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Words).
Qed.
End QcZF.

Module QblE.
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
Import QaA QGw QcXN QcXO QalQ Qr2 Qtj QbJC QcZF Qb9 Qpa Qb2W Qch3 QaNl Qas QY QT Qa2 QU QaKA QaD Qdf QrK Qj8 QQ Qac Qni QHP Qjo QxQ Qim Qi8 QkQ QaR QN Qaq QhU QdO Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.


 
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem YaUs(x ep e last:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl e=Yl x ->witer journal_guard journal_body e last ->Yl ep=Yl last ->
(G ep /\Yb1 x ep bs tx msg fence first) /\YjD x ep /\Yqj x ep bs tx msg /\Yfe x ep tx msg /\YHF x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Fe W Fl.
enough(End:(G last /\Yb1 x last bs tx msg fence first) /\YjD x last /\Yqj x last bs tx msg /\Yfe x last tx msg /\YHF x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last ep Fl Gt)(YeA x last ep bs tx msg fence first Pres(Ya1 last ep bs tx msg fence first Fl)))(conj(Yn3 x last ep Prot(Ymc last ep Fl))
(conj(YyU x last ep bs tx msg R(Yx8 last ep bs tx msg Fl))(conj(Ygn x last ep tx msg Words(Ygl last ep tx msg Fl))(Yaba x last ep log Fl Pass))))). }
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\Yb1 x last bs tx msg fence first) /\YjD x last /\Yqj x last bs tx msg /\Yfe x last tx msg /\YHF x last log)by exact(proj2 Post).
pose proof(Ymc x e Fe)as Pe.
pose proof(Yx8 x e bs tx msg Fe)as Re.
pose proof(Ya1 x e bs tx msg fence first Fe)as PeR.
pose proof(Ygl x e tx msg Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(Yak2 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YP _ _ _ _ B Mw)|].
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Yci;[exact FrEn|].
eapply YuC;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yc8D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(Yaba x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:Yo en hw).
{ unfold Yo;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yo in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold Yo in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(YeCN w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
refine(Ygn x w u tx msg KeepW _).
refine(Ygn w fin u tx msg _(Ygl fin u tx msg FrU)).
refine(Yft9 w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(YyU x fin u bs tx msg _(Yx8 fin u bs tx msg FrU)).
apply(YyU x w fin bs tx msg Rw);intro R.
refine(Yecm w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(Yn3 x fin u _(Ymc fin u FrU)).
apply(Yn3 x en fin).
- apply(Yn3 x w en Pw).
refine(Yn3 w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ymc _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold Yo in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YF6 low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(Yu7 en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(Yil en h rr c len Row Seg);unfold YA in C;lia.
+ assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YJ9 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin /\Yb1 en fin bs tx msg fence first).
{ split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u FrU(proj1 End))|].
apply(YeA x w u bs tx msg fence first Pres).
apply(YeA w en u bs tx msg fence first(YdNe w en bs tx msg fence first count FrEn)).
exact(YeA en fin u bs tx msg fence first(proj2 End)(Ya1 fin u bs tx msg fence first FrU)). }
pose proof(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(Yecr head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(YcNU en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
* exact(YftO head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+ assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(Yecs head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Ye6D en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
* exact(YftP head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End QblE.

Module QaHy.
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
Import QGw QblE QalQ Qr2 Qtj Qb9 Qpa Qas QY QoZ QT QU QTm QAU Qjq QQO QaD Qj8 QQ QaC QJ Qac Qi8 QN QyE Qam Qav.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem YiIF {F} root(start s t:state 64 F)child:
reached root start Yco s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
Yj s child 160<>panSem.Word(n2w 0) ->evaluate(Yco,s)=(None,t) ->
exists(x u:state 64 F),reached root start YXw x /\Yl x=Yl s /\
evaluate(YXw,x)=(None,u) /\Yl t=Yl u.
Proof.
intros Site Kind Kid Flag Run;destruct failed_prefix_shape as(Sel & Snap & Err).
rewrite Sel in Run,Site.
assert(G:eval s YRH=Some(ValWord(n2w 1)))by(unfold YRH;cbn[eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ s _ G))as At.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;change(evaluate(YcNa,s)=(None,t))in Run.
rewrite Snap in Run,At;destruct(YdH _ _ _ _ _ _ Run)as(snap & u & Read & B & ->).
set(x:=set_var(strlit "csnap")snap s)in *.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(bool_decide _)eqn:SH;[exact(proj1(bool_decide_spec _)SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s snap Read Sh))as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(Ykx 160)(panLang.Const(n2w 0)):exp 64)in *.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
assert(R:exists err,eval x(Ykx 160)=Some(ValWord err)).
{ unfold g in B;cbn[eval]in B;destruct(eval x(Ykx 160))as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err & R).
assert(Kx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(Ym5 _ _ _ _(QU.Ybc x _ _(n2w 160)Kx)R)as V.
assert(NZ:err<>n2w 0)by(intro Z;subst;exact(Flag V)).
assert(Test:eval x g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite R;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite Test in B;exists x,u;split;[exact(YaG7 _ _ _ _ _ _ Choice Test)|repeat split;try exact B].
Qed.

Lemma YaNQ {F} (s t:state 64 F)child:
mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
Yj s child 160<>panSem.Word(n2w 0) ->evaluate(Yco,s)=(None,t) ->
exists e w,Yl e=Yl s /\witer journal_guard journal_body e w /\Yl t=Yl w.
Proof.
intros M Kind Ch Fail Run.
destruct(YiIF _ s s t child(reached_root _ _)Kind Ch Fail Run)as(x & u & At & Fe & Body & End).
destruct(YbI _ _ _ _ _ Body Logic.I)as(vs & b & ls & rt & rv & z & _ & L & B & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(eq_trans(f_equal(@code _ _)Fe) (proj1 M))Fn L)as ->.
destruct(Y0i _ _ _ B)as(w & W & _ & ->).
exists(set_locals ls(dec_clock x)),w;split;[|split;[exact W|]].
- exact Fe.
- exact End.
Qed.

Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem Ydpx(x ep:state 64 F)child:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Ya x(strlit "kind")(n2w 2) ->Ya x(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Yco,x)=(None,ep) ->
(G ep /\Yb1 x ep bs tx msg fence first) /\YjD x ep /\Yqj x ep bs tx msg /\Yfe x ep tx msg /\YHF x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord K Ch Fail Run.
destruct(YaNQ x ep child M K Ch Fail Run)as(e & w & E & W & T).
exact(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep e w M Gx Lx Fit Before After Low Ord E W T).
Qed.
End Restore.
End QaHy.

Module Qsm.
Import Lia.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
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
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxa QoX Qjy Qcz Qep QmV QG QaZ QJ Qaf Qab QQ QN QT Qa1 Qca QU QY Qae Qac Qdu QaK QZ Qdy QbH QbE Qcy Qa5 Qbj QbK Qaj QbF QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL Qap QaE Qbq.
Import Qai.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnA Qld QZ Qac QQ QY Qaj QT QN QJ Qab Qaa Qaf QaPc Qae Qep Qam Qc5.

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
Import Qp2.

Import QdC Qai QcB.
Import Lia.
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
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq.

Import QF7 QaZZ.
Import Qb9n.
Import QaS4 QaCg.
Import Qa0Y.
Import Qa2Y QIT.
Import QFG QBf.
Import Qaa QCH QbA Qap QBQ QgW QC3 QaR Qbl QaF6 QaO8.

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
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QNE.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOZ Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ Qv2 QQO Qbre QFG QCH QBQ QBf Qr3 Qaq QrK QZ Qep.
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
Import QaA QgD Qas QT QdI QQO Qv2 QaKA QaD Qdf Qj8 QQ QbN7 QN QaO QcC.
Import Qpa Qb9 QalQ Qac Qad Qi8.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaA QalQ QasL Qpa Qcj Qv2 QuV QZ Qap QbW QbA Qaq Qad Qae.
Import alignment.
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
Import QaA QzN QKl QqH QJB Qqa Qbf QaG QaR QN Qaq Qar Qad.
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
Import QaO8 QaR Qu7 QBQ Qr3 Qac0 QaO.
Import QCH QBf QFG QaAh.
Import QF7 QaIJ Qj8 QaD QaF6 QaDo Qx2.
Import Q6D Qabi Qa8l Qa6Q QnA QdL QgD Qcj Qld.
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
Import QGw QblE QalQ Qr2 Qtj Qb9 Qpa Qas QY QoZ QT QU QTm QAU Qjq QQO QaD Qj8 QQ QaC QJ Qac Qi8 QN QyE Qam Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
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
Import QmV Qqj Qaj Qau.

Import QQO QaHy QdC Qai QcB QAd.
Import QgS QY.

Import Qnb.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yb2Q {F}(mid ep:state 64 F)child:
mapped mid ->YBQ mid child ->Y1n mid child ->evaluate(epilogue_call,mid)=(None,ep) ->
YBQ ep child /\(forall a,w2n Yy<=w2n a ->memory ep a=memory mid a) /\Y1n ep child.
Proof.
intros M Seed Data Run;destruct(Y7I mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- split;[exact(YSe mid ep child(f_equal(@memory _ _)Fr)(f_equal(@memaddrs _ _)Fr)(f_equal(@be _ _)Fr)Seed)|].
split;[intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fr)|exact(YarS mid ep child Fr Data)].
- assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(YdEs e w child Me(YarS mid e child Fe Data)
(YSe mid e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R & High & Dw).
split;[exact(YSe w ep child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
split;[|exact(YarS w ep child Fw Dw)].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.

 
Theorem YaVp input ctxt s0 k cut fin child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start cut ->reached QG.entry_call start Qcz.finish_body fin ->cut<=clock fin ->YD fin child ->
YBQ fin child /\(Yj fin child 160<>panSem.Word(n2w 0) ->Y1n fin child).
Proof.
intros D start(Live & Data & _)Fin Cut Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YaA6 start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
assert(Loop:reached driver head Ycc pre).
{ clear - Prefix;induction Prefix as[|x y P' IH Enter I];[apply YasN|].
destruct(YeF x Enter)as(w & G & Nz & Cl);eapply reached_child;[exact IH|apply(while_next_run _ _ _ w None y G Nz Cl I(or_introl eq_refl))]. }
assert(Late:cut+1<=clock pre).
{ destruct(YeF pre On)as(w & G & Nz & Tick).
pose proof(YaH _ _ _ _(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge))as T;change(clock fin<=clock pre-1)in T;lia. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Head Loop))as Mp.
assert(Mi:mapped(dec_clock pre))by exact Mp.
destruct(Ya4i _ site(proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
assert(Ev:YD(dec_clock pre)child).
{ unfold YD in *;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child))in Active.
rewrite Fs,End in Active;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Active.
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run)in Active.
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child))in Active;rewrite Mid in Active;exact Active. }
pose proof(Live head pre child Head Prefix On Late Ev)as Seed.
assert(Move:Y1n(dec_clock pre)child ->YBQ fin child /\Y1n fin child).
{ intros L.
assert(S:YBQ mid child)by exact(YSe(dec_clock pre)mid child
(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
destruct(Yb2Q mid ep child Mm S(YarS _ _ child Mid L)Run)as(R & _ & Le).
pose proof(eq_trans Fs End)as E.
exact(conj(YSe ep fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)R)(YarS ep fin child E Le)). }
pose proof(Data head pre site fin child Head Prefix On Late Route Fs Fin Ev)as Give.
destruct(classic(YWZ(dec_clock pre)))as[Clean|Dirty].
- pose proof(YbV6 _ _ _(proj1 Mi)Route Fs Clean)as E.
split;[exact(YSe(dec_clock pre)fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Seed)|].
intros Fail;change(Yj(Yl fin)child 160<>panSem.Word(n2w 0))in Fail;rewrite E in Fail.
exact(proj2(Move(Give(or_intror Fail)))).
- destruct(Move(Give(or_introl Dirty)))as(R & L);exact(conj R(fun _=>L)).
Qed.

 
Theorem YcmJ {F}(fin ready mid:state 64 F)child:
mapped ready ->Yl ready=Yl fin ->Ya ready(strlit "kind")(n2w 2) ->Ya ready(strlit "child")child ->
Yj ready child 160<>panSem.Word(n2w 0) ->YBQ ready child ->
(Yj fin child 160<>panSem.Word(n2w 0) ->Y1n fin child) ->
evaluate(Yco,ready)=(None,mid) ->
YBQ mid child /\forall a,w2n Yy<=w2n a ->memory mid a=memory ready a.
Proof.
intros M Frame Kind Ch Fail Seed Data Run.
assert(L:Y1n ready child).
{ apply(YarS fin ready child Frame);apply Data.
change(Yj(Yl fin)child 160<>panSem.Word(n2w 0));rewrite <-Frame;exact Fail. }
destruct(YaNQ ready mid child M Kind Ch Fail Run)as(e & w & Fe & W & Fw).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(YdEs e w child Me(YarS ready e child Fe L)
(YSe ready e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R & High & _).
split;[exact(YSe w mid child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.

Lemma Yf6b input ctxt s0 k cut head pre site fin rec off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->cut+1<=clock pre ->
reached QG.entry_call start YU(dec_clock pre) ->
follows_route Yvv YU(dec_clock pre)Ylz site ->
child_run Ylz site Qcz.finish_body fin ->
FLOOKUP(globals pre)(strlit "cur_cont")=Some(ValWord rec) ->~YWZ(dec_clock pre) ->
(FLOOKUP(globals pre)(strlit "journal_n")<>Some(ValWord(n2w 0)) ->
w2n Yy<=w2n(rec+n2w off)%w) ->
Yj fin rec off=Yj(dec_clock pre)rec off.
Proof.
intros D start(Live & Restore & _)H P On Late At Route Edge Cur Dirty High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ya4i _ site(proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);rewrite Fin,End,<-Mid.
change(memory ep(rec+n2w off)%w=memory mid(rec+n2w off)%w).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
- pose proof(Ydtq mid ep(proj1 Mm)Zero Run)as Eq.
change(Yj(Yl ep)rec off=Yj(Yl mid)rec off);now rewrite Eq.
- destruct(YeD input ctxt s0 k QG.entry_call YU(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child & Ev).
pose proof(Ydvt _ _ _ Route Step)as AtMid.
assert(F:YD fin child).
{ unfold YD;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yd3 _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YBQ mid child)by exact(YSe(dec_clock pre)mid child
(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
apply(proj1(proj2(Yb2Q mid ep child Mm S(YarS _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))).
apply High.
intros J;apply Populated;change(FLOOKUP(globals(Yl mid))(strlit "journal_n")=Some(ValWord(n2w 0)));now rewrite Mid.
Qed.

Theorem Yf6c input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->Ycmp start ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Qcz.finish_body fin ->lower<=clock fin ->
exists ev rec,YD fin ev /\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YG ev /\
YWP(Y8(memory fin)rec 48)(Y8(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaA6 start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head Ycc pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YasN|].
destruct(YeF a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeF pre On)as(w & G & Nz & Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaH _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YD fin ev)by exact(eq_trans(YaHd _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Yetw _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(YWZ(dec_clock pre)))as[Clean|Dirty].
- pose proof(YbV6(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(Yf6b input ctxt s0 k lower head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YWs _ _ _ C Site CurFin)as(kind & Kind & NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Y8 in *;change(YWP(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.







 
Theorem Yafz input ctxt s0 k cut fin ready mid child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start cut ->reached QG.entry_call start Qcz.finish_body fin ->YD fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->YG child ->
reached Qcz.finish_body fin Yco ready ->Yl ready=Yl fin ->
Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->
evaluate(Yco,ready)=(None,mid) ->cut<=clock mid ->YdpA ready mid rec child.
Proof.
intros D start Inputs Fin Active Cur LowRec Fc Stage Frame Ch Kind Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(YaH _ _ _ _ Stage)as T2.
destruct(YaVp input ctxt s0 k cut fin child D Inputs Fin ltac:(lia)Active)as(R & Data).
pose proof(YSe fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
destruct(classic(Yj ready child 160=panSem.Word(n2w 0)))as[Clean|Failed].
- exact(proj2(proj2 Inputs)fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time).
- destruct(YcmJ fin ready mid child(path_mapped _ _ _ _ M Visit)Frame Kind Ch Failed Seed Data Run)as(Rm & High).
split;[exact Rm|split].
+ intros a Up _;apply High;change(w2n Yy)with scratchStart;lia.
+ assert(W:forall i,List.In i[64;192] ->memory mid(child+n2w i)%w=memory ready(child+n2w i)%w);
[|unfold spendable,Ybh,Yj;rewrite !W by(cbn;tauto);lia].
intros i I;apply High;change(w2n Yy)with scratchStart;pose proof Fc as(L & Roof & _);change(w2n child+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.

Theorem Yf6G input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->(forall fin child,reached QG.entry_call start Qcz.finish_body fin ->YD fin child ->YG child) ->
(forall fin,reached QG.entry_call start Qcz.finish_body fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec) ->
Yf1 start 0 ->YbPG start.
Proof.
intros D start Sites Records Cursors Inputs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
destruct(YhG start M(Qau.Yad _ _ _ D)(YhK _ C Sites))as(U & P).
apply(YkTD start C);intros s child At Ch.
destruct(Yktx start s child C At Ch)as(head & pre & site & fin & ready & mid & Head & Prefix & On & Route & Fs & Fin & Active & Stage & Frame & Child & Run & Mem & Dom & Byte).
destruct(YaVp input ctxt s0 k 0 fin child D Inputs Fin(N.le_0_l _)Active)as(R & Data).
pose proof(YSe fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
apply(YSe mid s child Mem Dom Byte).
destruct(classic(Ya ready(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YawZ ready mid Other Run)].
pose proof(Yn _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(Records fin child Fin Active)as Fr.
destruct(Cursors fin Fin)as(rec & Cur & LowRec).
exact(proj1(Yafz input ctxt s0 k 0 fin ready mid child rec D Inputs Fin Active Cur LowRec Fr Stage Frame Child Kind Run(N.le_0_l _))).
Qed.
End Qsm.

Module Qafj.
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
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad Ql7 Qb0 Qab QA4 QaJ QU Qak QY Qc2.

Import Qbc7 Qas7 QO4 QhD Qav Qbz Qa2 QaF QaZ Qaw QbR QJF.
Import alignment.

 
Theorem YkjY {F}(s pub:state 64 F)hp fp sp x:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
follows_route allocation_route Yaq s Yth pub ->w2n x+8<=w2n hp ->
memory pub x=memory s x /\FLOOKUP(globals pub)(strlit "bo")=Some(ValWord hp) /\
exists top,Yo pub top /\w2n hp+88<=w2n top<=w2n Yy.
Proof.
intros Ms P O Route Low.
destruct Route as(q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(Alloc:evaluate(YtI,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(YpV,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a hp fp sp Ms P O Alloc)as(Bo & Pa & Oa & Gap).
assert(Ma:memory a=memory s).
{ clear Ea Eb Clear Bo Pa Oa Gap.
unfold YtI in Alloc;rewrite evaluate_eqn in Alloc;cbn[evaluate_body eval extra.OPT_MMAP]in Alloc.
rewrite(proj1 Ms)in Alloc;cbn[option.OPTION_BIND]in Alloc;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate Alloc|];rewrite fix_clock_evaluate in Alloc.
destruct(evaluate(pc,_))as[[r|]z]eqn:Bd;[destruct r|];try discriminate Alloc.
destruct(negb _);[discriminate Alloc|];destruct(is_valid_value _ _ _ _);[injection Alloc as <-|discriminate Alloc].
destruct(YAB _ _ _ _(dec_clock s)z hp fp sp _(proj1 Ms)P O L Bd)as(_ & _ & _ & _ & Mem).
exact Mem. }
pose proof(YP _ _ _ _ Alloc Ms)as Ma'.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
assert(Room:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(Yaa hp(n2w 88)));lia).
assert(G:globals b=globals a)by(apply(Ybpg a b hp(proj1 Ma')Bo);[exact Al|exact Room|exact Clear]).
assert(Mb':forall y,w2n y+8<=w2n hp ->memory b y=memory a y).
{ intros y Y;destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Bo in Args;injection Args as <-.
destruct(Y2T a mid 88 hp p ls sh ret ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma')Look Al Room Body)as(_ & Keep).
apply Keep;left;lia. }
set(array:=Yaa hp(n2w 88))in *.
assert(Pb:YaL b array fp sp)by(unfold YaL;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YP _ _ _ _ Clear Ma')).
destruct(YoS[seq_second]YbCm _ _ _ _ _ Yth b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(YaUe b vs Args)as(n & Ntx & ->);set(top:=Yaa array(YFE n)).
rewrite(proj1 Mb)in L;destruct(YAB _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp)).
{ rewrite(Qa2.Ybw(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in *.
assert(Wrote:evaluate(Yfgi,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbE bound d _(loc "txs")_ array(Ydy bound _ _ 24 Gb)V Wrote)as(D & Value & Keep).
destruct(Ybi _ _ _ _ Wrote)as(Ld & Gd).
split;[|split;[rewrite Gd;exact Gb|exists top;split;[unfold Yo;rewrite Gd;exact(proj1 Pm)|split;[unfold top;lia|exact(proj1(proj2 Om))]]]].
rewrite Keep;[|intro E;rewrite E in Low;rewrite Yq in Low by(pose proof(w2n_lt array);lia);lia].
change(memory mid x=memory s x);rewrite Mem;change(memory b x=memory s x);rewrite Mb' by exact Low;rewrite Ma;reflexivity.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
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
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Import QJF.
Import Qqh Qaw1 QOd QagF QaL QaS Qc7 Qd5 Qbu Qah QgF Qbd QaY QZ Qdb.
Import Qbc7 QbH.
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
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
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
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP Qah Qbd.
Import QFT QagF QaS Qaa QaB Qc7 QZ QaJ.
Import Qaw1 Qdy Qag Qav QaC Qkr.
Import Qa6H QaOx QaGT QaL Qqh QcL.
Local Opaque evaluate Yi guestAst.

Lemma YfMn {F}(p q:prog 64)(s t:state 64 F):
descend declaration_tail p=Some q ->child_run p s q t ->memory t=memory s /\globals t=globals s.
Proof. intros Dq Run;destruct Run;cbn[descend]in Dq;try discriminate;split;reflexivity. Qed.

 
Theorem YiFe {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start Yjd en ->
exists u,reached QG.entry_call start YoP u /\reached YoP u Yjd en /\
globals en=globals u /\memory en=memory u.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(Ygb Ycmo Yl2 YbYH Decl Parents QG.entry_call start en Yjd
(proj1 M)eq_refl eq_refl Site eq_refl)as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & E)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT Yb49(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YdIy p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[eapply reached_child;[apply reached_root|exact Edge]|subst en;split;reflexivity]].
Qed.

Example block_environment_checked:
forallb(Qah.entry_ok(strlit "be")YnH)(functions guestAst)=true /\
keeps_key(strlit "be")YnH Yjd=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Y2N {F}(start b:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YkD b ->lower<=clock b ->
exists before,reached QG.entry_call start YoP before /\reached YoP before YkD b /\
FLOOKUP(globals b)(strlit "be")=FLOOKUP(globals before)(strlit "be") /\
forall x hp,Yo before hp ->w2n x+8<=w2n hp ->memory b x=memory before x /\FLOOKUP(globals b)(strlit "bo")=Some(ValWord hp).
Proof.
intros M B U P At Cut.
destruct array_to_beacon_checked as(Route & Scan).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(pub & Pub & Path1).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(Yd3 _ _ _ _ _ Path1)as R1.
pose proof(YaH _ _ _ _ R1)as T1.
destruct(Ye9 _ _ _ _ start pub block_array_path(proj1 M)Pub)as(s & Rs & Path2).
pose proof(Yd3 _ _ _ _ _ Path2)as R2;pose proof(YaH _ _ _ _ R2)as T2.
assert(Arenas:Y7 s).
{ refine(YkX Yid start s Yaq lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B U P eq_refl Rs _).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- lia. }
destruct Arenas as(hs & fs & ss & Ps & Os).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(Ye9 _ _ _ _ start s(proj1 count_read_path) (proj1 M)Rs)as(e0 & Re & Path3).
pose proof(Yd3 _ _ _ _ _ Path3)as R3.
assert(Me:memory s=memory e0 /\globals s=globals e0).
{ destruct Path3 as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & -> & ->).
destruct(YfMn _ _ _ _ D1 E1)as(Ma & Ga);destruct(YfMn _ _ _ _ D2 E2)as(Mb & Gb).
split;congruence. }
destruct(YiFe start e0 M Re)as(before & Rb & Edge & Gb & Mb).
exists before;split;[exact Rb|split;[exact(Yn _ _ _ _ _ _ Edge(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2 R1)))|split]].
{ rewrite(proj2(Yam _ _(proj1 block_environment_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Re)) (proj2 block_environment_checked)
(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2 R1)))),Gb;reflexivity. }
intros x hp Hp Low.
assert(Eh:hs=hp).
{ unfold Yo in Hp;pose proof(proj1 Ps)as H;rewrite(proj2 Me),Gb,Hp in H;injection H as ->;reflexivity. }
subst hs.
destruct(YkjY s pub hp fs ss x Ms Ps Os Path2 Low)as(Kpub & Bo & top & Top & Fit).
set(fr:=Yij x(memory pub x)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n hp+32)by(intros a ->;lia).
assert(Ready:Y7M pub hp(w2n hp+88)fr).
{ split;[exact Bo|split;[exists top;split;[exact Top|lia]|reflexivity]]. }
destruct(YhiP _ pub b hp fr Mp Own Ready(YxG _ _ _ _ _ pub b Route Scan(proj1 Mp)Path1))as(Bb & _ & Cell).
split;[|exact Bb].
change(memory b x=memory pub x)in Cell;rewrite Cell,Kpub,(proj1 Me),Mb;reflexivity.
Qed.
End Qafj.

Module QciF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Lemma YdOQ {F}(start st:state 64 F):code start=Yi ->reached QG.entry_call start YavZ st ->
exists en si pl raw,reached QG.entry_call start YfU en /\Ya en(strlit "si")si /\Yj en si 0=panSem.Word pl /\Yj en pl 0=panSem.Word raw /\Ya st(strlit "raw")raw.
Proof.
intros Code At;destruct raw_header_route as(U & Frame & U2 & F2).
destruct(Ye9 _ _ _ _ _ _ U2 Code At)as(atbyte & Byte & q & after & [= <-] & Edge & Rem).
destruct(Ye9 _ _ _ _ _ _ U Code Byte)as(en & Site & a1 & u & [= <-] & E1 & a2 & v & [= <-] & E2 & Tail).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(pl & ->);destruct(YJV en(strlit "si")0 pl V)as(si & Si & Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yhm _ _ _ V)as(raw & ->);destruct(YJV _(strlit "pl")0 raw V)as(pl2 & Pl & Raw)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
exists en,si,pl,raw;split;[exact Site|split;[exact Si|split;[exact Object|split;[exact Raw|]]]].
inversion Edge;subst;lazymatch goal with E:evaluate(YauM,atbyte)=(None,?st2)|-_=>unfold Ya;rewrite(Yre Yce0 Ycgv byte_tail YavZ(strlit "raw")st2 st(proj2 U2)F2(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ Code _ _ Byte))Rem),(YaEA _ _ _ _ E)end.
lazymatch type of Tail with follows_route _ _ ?bound _ _=>rewrite(Yre Yecw YdOj YexW(Seq YauM byte_tail) (strlit "raw")bound atbyte(proj2(proj2 U))Frame(YN _ _ Code _ _ Site)Tail);apply YaS end.
Qed.
End QciF.

Module Qctv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qiq QbFM Qdr QdP Qlb QT QU QbH QnH Qne Qax QahG Qafg QZ QaJ QaF Qbw Qcw QfM Qcu QcI QbO Qdg Qct QaN QgH Qd5 QaZ Qbz QaM QQ QapV Qdb Qat QfC Qab Qai QcL QabG QciF QdB Qf9 QpR Qaf Qao QJ Qaa QN Qc7 Qa3 QG QOe Qad QcN Qam QQM Qav Qaw Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition hinv {F}(s:state 64 F)(hv:word 64)(V:word 64->word_lab 64):=
mapped s /\Ya s(strlit "h")hv /\
(exists hp,Yo s hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n Yy) /\
forall x,w2n hv+24<=w2n x ->w2n x+8<=w2n hv+40 ->memory s x=V x.

Lemma YcS2 {F}(s t:state 64 F)hv V hp:hinv s hv V ->mapped t ->Ya t(strlit "h")hv ->
Yo t hp ->w2n hv+40<=w2n hp ->w2n hp<=w2n Yy ->
(forall x,w2n x+8<=w2n hv+40 ->memory t x=memory s x) ->hinv t hv V.
Proof.
intros(_ & _ & _ & W)Mt Ht P Lo Hi K;split;[exact Mt|split;[exact Ht|split;[exists hp;auto|]]].
intros x A B;rewrite K by lia;exact(W x A B).
Qed.

Definition Yf8t(a:exp 64):=match YyK(strlit "h")a with Some off=>(40<=?off)&&(off<=?4096)|None=>false end.
Lemma Yi1q {F} mk g(t s:state 64 F)a e q hv V:
mk(Seq(panLang.Store a e)q)=false ->caller_path mk g t(Seq(panLang.Store a e)q)s ->hinv s hv V ->
Yf8t a=true ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I Ok;unfold Yf8t in Ok;destruct(YyK _ a)as[off|]eqn:Off;[|discriminate Ok].
apply andb_true_iff in Ok as(R1 & R2);apply N.leb_le in R1;apply N.leb_le in R2;assert(Rg:40<=off<=4096)by lia;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(YzM _ _ _ _ _ _ Nm Path)as(s' & E & P').
destruct(Ybi _ _ _ _ E)as(L & G).
exists s';split;[exact P'|split;[|exact L]].
pose proof(YamU _ _ _ s hv Off H)as A.
assert(Ad:w2n(hv+n2w off)%w=w2n hv+off)by(apply Yq;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YcS2 s s' hv V hp I(YP _ _ _ _ E M));
[unfold Ya;rewrite L;exact H|unfold Yo;rewrite G;exact Hp|lia|lia|].
intros x X;exact(Ysh s s' a e(hv+n2w off)%w(w2n hv+40)M A ltac:(lia)E x ltac:(lia)).
Qed.

Lemma Yi1k {F} mk g(t s:state 64 F)k sh e q hv V:
mk(Dec k sh e q)=false ->caller_path mk g t(Dec k sh e q)s ->hinv s hv V ->k<>strlit "h" ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
assert(Step:exists v,caller_path mk g t q(set_var k v s))
by(inversion Path;subst;try congruence;eauto).
destruct Step as(v & P').
exists(set_var k v s);split;[exact P'|split;[|intros y Y;exact(YgK _ _ _ _(fun Q=>Y(eq_sym Q)))]].
apply(YcS2 s(set_var k v s)hv V hp I M);[unfold Ya;rewrite YgK by exact Nk;exact H|exact Hp|lia|lia|intros;reflexivity].
Qed.

Lemma Yi1n {F} mk g(t s:state 64 F)c eid ex q hv V:
mk(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)=false ->caller_path mk g t(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)s ->hinv s hv V ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I.
destruct(YzM _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[vv|];[|discriminate E].
destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact(conj I eq_refl).
Qed.

Lemma YexD {F} mk g(t s:state 64 F)k sh f args q hv V:
mk(DecCall k sh f args q)=false ->caller_path mk g t(DecCall k sh f args q)s ->hinv s hv V ->k<>strlit "h" ->
f=strlit "alloc" \/f=strlit "block_rlp_length" ->
exists s' hp,caller_path mk g t q s' /\hinv s' hv V /\(f=strlit "alloc" ->Ya s' k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n Yy) /\
forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk Ff;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(YQm _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & Ent & Run & Edge & P').
eexists _,hp;split;[exact P'|cut(forall y,y<>k ->FLOOKUP(locals(set_var k val(set_locals(locals s)z)))y=FLOOKUP(locals s)y);
[intros Ly;cut(hinv(set_var k val(set_locals(locals s)z))hv V /\(f=strlit "alloc" ->Ya(set_var k val(set_locals(locals s)z))k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n Yy));
[intros(A1 & A2);exact(conj A1(conj A2 Ly))|]|intros y Y;rewrite YgK by(intro Q;apply Y;exact(eq_sym Q));reflexivity]].
pose proof Ent as(vs & Args & Look & Tick).
destruct Ff as[->| ->].
- destruct(Ybbl s z(strlit "alloc")args pc ls rt val hp eq_refl M Ent Run Hp Hi)as((top & Top & Grow & Cap) & Keep & _).
pose proof(tracked_return s z(strlit "alloc")args pc ls rt val hp(proj1 M)eq_refl Ent Run Hp)as ->.
split;[|intros _;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|split;[exact Lo|exact Hi]]].
apply(YcS2 s _ hv V top I);
[exact(YP _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold Ya;rewrite YgK by exact Nk;exact H|exact Top|lia|exact Cap|intros x X;exact(Keep x ltac:(lia))].
- assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YdjW(set_locals ls(dec_clock s))z hp val M Hp Hi Run)as(Hz & Keep).
split;[|intros Bad;discriminate Bad].
apply(YcS2 s _ hv V hp I);
[exact(YP _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold Ya;rewrite YgK by exact Nk;exact H|exact Hz|lia|exact Hi|intros x X;exact(Keep x ltac:(lia))].
Qed.

Lemma Yi1t {F} mk g(t s:state 64 F)o k n q hv V z:
mk(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)=false ->
caller_path mk g t(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)s ->hinv s hv V ->
o=Some(None,None) ->Ya s k z ->w2n hv+40<=w2n z ->w2n z<=w2n Yy ->w2n n<=4096 ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I -> Kz Zlo Zhi Nb;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(YzM _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
pose proof E as E';destruct(YbI _ _ _ _ _ E' Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
split;[|reflexivity].
cbn[extra.OPT_MMAP eval]in Args;rewrite Kz in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),YX1 in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Gl:globals u=globals s)by exact(YaW6 entry u _(proj1 M)Run).
apply(YcS2 s _ hv V hp I);[exact(YP _ _ _ _ Run(M:mapped entry))|exact H|unfold Yo;cbn[globals set_locals];rewrite Gl;exact Hp|lia|lia|].
intros x X.
assert(N1:w2n n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(N2:w2n z+w2n n<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Zhi;lia).
assert(N3:w2n x+8<=w2n z \/w2n z+w2n n<=w2n x)by lia.
assert(Dz:Ya entry(strlit "dst")z)by reflexivity.
assert(Nz:Ya entry(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;reflexivity).
pose proof(Ya6l entry z(w2n n)x Dz Nz N1 N2 N3)as Sep.
exact(YgH(Yh guestFn_memzero)entry x(proj1 M)Sep(_,entry)(reached_root _ _)eq_refl _ _ Run).
Qed.

Definition YbfY(p:prog 64):=match p with
|Seq(panLang.Call _ f(panLang.Load _(Op _[Var Local x;panLang.Const c])::_))_=>
bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(x=strlit "pl") &&(w2n c=?32)
|_=>false end.
Definition Ydhj:=match YavZ with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YfXI:=Eval vm_compute in Ydhj.
Example field_stores_shape:Ydhj=YfXI.
Proof. vm_compute;reflexivity. Qed.

Lemma YhEF {F} mk g(t s:state 64 F)p:caller_path mk g t p s ->mk p=true ->t=s.
Proof. intros P M;inversion P;subst;congruence. Qed.

Definition kept {F}(s:state 64 F)(hv:word 64)(ks:list varname):=
List.Forall(fun k=>exists w,Ya s k w /\w2n hv+40<=w2n w /\w2n w<=w2n Yy)ks.
Lemma kept_same {F}(s s':state 64 F)hv ks:locals s'=locals s ->kept s hv ks ->kept s' hv ks.
Proof. intros L K;eapply List.Forall_impl;[|exact K];intros k(w & Hw & B);exists w;split;[unfold Ya;rewrite L;exact Hw|exact B]. Qed.
Lemma Ygfc {F}(s s':state 64 F)hv ks k:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
memb k ks=false ->kept s hv ks ->kept s' hv ks.
Proof.
intros L Nm K;apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(w & Hw & B).
exists w;split;[|exact B];unfold Ya;rewrite L;[exact Hw|].
intros ->;unfold memb in Nm;assert(T:existsb(fun x=>bool_decide(k=x))ks=true)by(apply existsb_exists;exists k;split;[exact Y|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
Lemma Yge5 {F}(s s':state 64 F)hv ks k w:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
Ya s' k w ->w2n hv+40<=w2n w ->w2n w<=w2n Yy ->kept s hv ks ->kept s' hv(k::ks).
Proof.
intros L Hw Lo Hi K;constructor;[exists w;auto|].
apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(v & Hv & B).
destruct(decide(y=k))as[->|Ne];[exists w;auto|exists v;split;[unfold Ya;rewrite L by exact Ne;exact Hv|exact B]].
Qed.

Ltac hdr_walk_step P I K :=
lazymatch type of P with caller_path ?mk ?g ?t ?p ?st=>lazymatch p with
|Seq(panLang.Store ?a ?e)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(Yi1q mk g t st a e q _ _ eq_refl P I ltac:(vm_compute;reflexivity))as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|Dec ?k ?sh ?e ?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(Yi1k mk g t st k sh e q _ _ eq_refl P I ltac:(discriminate))as(s' & P' & I' & L');
pose proof(fun Hm=>Ygfc _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|Seq(If ?c(panLang.Raise ?eid ?ex)panLang.Skip)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(Yi1n mk g t st c eid ex q _ _ eq_refl P I)as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args(Seq(panLang.Call ?o(strlit "memzero")[Var Local ?k2;panLang.Const ?n])?q)=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in
let s2:=fresh "s" in let P2:=fresh "P" in let I2:=fresh "I" in let L2:=fresh "L" in let K1:=fresh "K" in let K2:=fresh "K" in
destruct(YexD mk g t st k sh f args _ _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(Yge5 _ _ _ _ k z L' Kz Zlo Zhi K)as K1;clear A P I K L';
destruct(Yi1t mk g t s' o k2 n q _ _ z eq_refl P' I' eq_refl Kz Zlo Zhi ltac:(vm_compute;discriminate))as(s2 & P2 & I2 & L2);
pose proof(kept_same _ _ _ _ L2 K1)as K2;clear P' I' K1 L2 Kz Zlo Zhi;hdr_walk_step P2 I2 K2
|DecCall ?k ?sh(strlit "alloc")?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YexD mk g t st k sh(strlit "alloc")args q _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(Yge5 _ _ _ _ k z L' Kz Zlo Zhi K)as K';clear A P I K L' Kz Zlo Zhi;hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YexD mk g t st k sh f args q _ _ eq_refl P I ltac:(discriminate)(or_intror eq_refl))as(s' & z & P' & I' & _ & L');
pose proof(fun Hm=>Ygfc _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|_=>rewrite(YhEF _ _ _ _ _ P ltac:(vm_compute;reflexivity));exact(conj I K)
end end.

Theorem YiJT {F}(t s:state 64 F)hv V:
caller_path YbfY indexed_transactions t Ydhj s ->hinv s hv V ->
hinv t hv V /\kept t hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"].
Proof.
intros P I;rewrite field_stores_shape in P;unfold YfXI in P.
assert(K:kept s hv[])by constructor.
hdr_walk_step P I K.
Qed.


Definition site_mark(p:prog 64):=match p with Seq(panLang.Store a v)_=>
match YyK(strlit "h")a,YyK(strlit "raw")v with Some 24,Some 32=>true|_,_=>false end|_=>false end.
Definition Yb0k:=match find_binding(strlit "h")YfU with Some b=>b|None=>panLang.Skip end.
Definition Ybni:=match Yb0k with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yg7E:=spine_route YbfY YavZ.
Definition Ycft:=spine_route Ychb Yb0k.
Example header_routes:
unique_route Yg7E YbfY YavZ indexed_transactions /\
spine_check Yg7E YbfY YbfY YavZ=true /\
unique_route Ycft YdOj Yb0k(Seq YauM byte_tail) /\
slot_route(strlit "h")(List.tl Ycft)Ybni=true /\
unique_route(List.tl Ycft)YdOj Ybni(Seq YauM byte_tail) /\
slot_route(strlit "h")Yce0 byte_tail=true /\
Yb0k=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]Ybni /\
List.hd seq_first Ycft=binding_tail /\
YavZ=Seq(panLang.Store(increment(strlit "h")(n2w 24))(increment(strlit "raw")(n2w 32)))
(Seq(panLang.Store(increment(strlit "h")(n2w 32))(increment(strlit "raw")(n2w 52)))Ydhj) /\
YjK[]Ybni=true /\YhO Ybni=true /\
excludes_site YlV YC7 Ybni=true /\
forallb(YaE site_mark Qct.writer_family)(functions guestAst)=true /\
site_mark YavZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YdyF(p:prog 64):=match p with
|DecCall k One f[panLang.Const w]_=>bool_decide(k=strlit "h") &&bool_decide(f=strlit "alloc") &&(w2n w=?248)
|_=>false end.
Example header_alloc_closed:
forallb(YaE YdyF YlE)(functions guestAst)=true /\
forallb(YaE YdyF Yjl)(functions guestAst)=true /\YdyF Yb0k=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi1K {F}(start a0:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yb0k a0 ->
lower<=clock a0 ->Yo a0 hp ->w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct header_alloc_closed as(C & I & Mk).
assert(A:Y7 a0).
{ refine(YkX YdyF start a0 Yb0k lower C I eq_refl eq_refl _ _ _ M B U P Mk At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _).
unfold Yo in Ptr;rewrite Ptr in H;injection H as <-;exact Lim.
Qed.

 
Theorem Yi1U {F}(start pre:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start indexed_transactions pre ->
exists st hv raw,reached QG.entry_call start YavZ st /\Ya st(strlit "raw")raw /\
Ya st(strlit "h")hv /\Ya pre(strlit "h")hv /\
memory pre(hv+n2w 24)%w=panSem.Word(raw+n2w 32)%w /\memory pre(hv+n2w 32)%w=panSem.Word(raw+n2w 52)%w /\
kept pre hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"] /\
exists hp,Yo pre hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n Yy.
Proof.
intros M B U Sv Tpre Rpre.
destruct header_routes as(U1 & S1 & U2 & Sl2 & U2r & Sl3 & Hb & Hd & Hs & Marks & Pure & NoMem & Excl & Obs).
destruct raw_header_route as(_ & _ & Ub & _).
destruct output_floor_checks as(_ & Closed & _).
destruct(Ye9 _ _ _ _ start pre U1(proj1 M)Rpre)as(st & Rst & Route).
pose proof(path_mapped _ _ _ _ M Rst)as Mst.
pose proof(YxG _ _ _ _ _ st pre U1 S1(proj1 Mst)Route)as Lp.
 
destruct(Ye9 _ _ _ _ start st Ub(proj1 M)Rst)as(atb & Rb & Route2).
pose proof(Yd3 _ _ _ _ _ Route2)as R2.
destruct Route2 as(q1 & aft & [= <-] & Eb & Rest2).
destruct(Ye9 _ _ _ _ start atb U2(proj1 M)Rb)as(a0 & Ra0 & Route3).
pose proof(Yd3 _ _ _ _ _ Route3)as R3.
assert(Ta0:lower<=clock a0)by(pose proof(YaH _ _ _ _(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Lp))));lia).
assert(Ar:Ycft=binding_tail::List.tl Ycft)by(vm_compute;reflexivity).
rewrite Ar in Route3,U2;destruct Route3 as(q0 & b0 & D0 & Edge0 & Rest3).
rewrite Hb in D0,Edge0,U2;cbn[descend]in D0;injection D0 as <-.
pose proof(YN _ _(proj1 M)_ _ Ra0)as C0.
destruct(YoS _ _ _ _ _ _ _ _ a0 b0 U2 C0 Edge0)as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite C0,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st0)=_=>destruct(YdK st0 z _ ret C0 eq_refl Call)as(p & Ptr & Space & Lim & -> & Mem & G)end.
change(Yo a0 p)in Ptr.
assert(Ma0:mapped a0)by exact(path_mapped _ _ _ _ M Ra0).
pose proof(Yi1K start a0 lower p M B U Sv Ra0 ltac:(lia)Ptr)as Pl.
specialize(Space Pl).
set(b0:=set_var(strlit "h")(ValWord p)(set_locals(locals a0)z))in *.
 
assert(Hb0:Ya b0(strlit "h")p)by(unfold b0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]).
pose proof(Yre _ _ _ _(strlit "h")b0 atb U2r Sl2(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ Ra0 Edge0))Rest3)as K1.
inversion Eb;subst;match goal with E:evaluate(YauM,atb)=(None,?a2)|- _=>
pose proof(YaEA _ _ _ _ E)as K2;
pose proof(Yre Yce0 Ycgv byte_tail YavZ(strlit "h")a2 st(proj2 Ub)Sl3
(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _(proj1 M)_ _ Rb))Rest2)as K3 end.
assert(Hst:Ya st(strlit "h")p)by(unfold Ya in *;rewrite K3,K2,K1;exact Hb0).
 
pose proof(reached_child _ _ _ _ _ _ Ra0 Edge0)as Rb0.
pose proof(YN _ _(proj1 M)_ _ Rb0)as Cb0.
assert(NoInit:forall q st0 args,reached Ybni b0 q st0 ->YJ q(strlit "mem_init")args ->False).
{ intros q st0 args R Here;pose proof(YaT _ _ Closed _ _ _ _ Cb0 NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
change(w2n(n2w 248:word 64))with 248 in Space.
assert(Fb:YjF(Ykk(w2n p+248))b0).
{ exists(Yaa p(n2w 248));split;[unfold b0;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|lia]. }
assert(Rs:reached Ybni b0 YavZ st).
{ exact(Yn _ _ _ _ _ _(Yd3 _ _ _ _ _ Rest3)R2). }
destruct(Ym0 Ybni b0(w2n p+248)Cb0 NoInit site_mark Excl Marks Pure Fb YavZ st Rs Obs)
as(hs & Hs0 & Lhs & Uhs).
 
rewrite Hs in Lp.
pose proof(fun H=>YzM _ _ _ _ _ _ H Lp)as X1;specialize(X1 eq_refl);destruct X1 as(st1 & E1 & Lp1).
pose proof(fun H=>YzM _ _ _ _ _ _ H Lp1)as X2;specialize(X2 eq_refl);destruct X2 as(st2 & E2 & Lp2).
destruct(YdOQ start st(proj1 M)Rst)as(en & si & pl & raw & _ & _ & _ & _ & Raw).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Hst)(Ybc _ _ _ _ Raw)E1)as(_ & W1 & K1').
destruct(Ybi _ _ _ _ E1)as(L1 & G1).
assert(Hst1:Ya st1(strlit "h")p)by(unfold Ya;rewrite L1;exact Hst).
assert(Raw1:Ya st1(strlit "raw")raw)by(unfold Ya;rewrite L1;exact Raw).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Hst1)(Ybc _ _ _ _ Raw1)E2)as(_ & W2 & K2').
destruct(Ybi _ _ _ _ E2)as(L2 & G2).
assert(Off24:w2n(p+n2w 24)%w=w2n p+24)by(apply Yq;change(w2n Yy)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Off32:w2n(p+n2w 32)%w=w2n p+32)by(apply Yq;change(w2n Yy)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:(p+n2w 24)%w<>(p+n2w 32)%w)by(intro Q;apply(f_equal(@w2n 64))in Q;lia).
assert(I2:hinv st2 p(memory st2)).
{ split;[exact(YP _ _ _ _ E2(YP _ _ _ _ E1 Mst))|split;[unfold Ya;rewrite L2;exact Hst1|split;[|intros;reflexivity]]].
exists hs;split;[unfold Yo;rewrite G2,G1;exact Hs0|split;[lia|exact Uhs]]. }
pose proof(YiJT pre st2 p(memory st2)Lp2 I2)as((_ & Hpre & Floor & Words) & Kp).
exists st,p,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hpre|split;[|split;[|split;[exact Kp|exact Floor]]]]]]].
- rewrite(Words(p+n2w 24)%w ltac:(lia)ltac:(lia)),K2' by exact Ne;exact W1.
- rewrite(Words(p+n2w 32)%w ltac:(lia)ltac:(lia));exact W2.
Qed.



 
Fixpoint has_index_site(p:prog 64):bool:=YbfY p || match p with
|Seq a b|If _ a b=>has_index_site a || has_index_site b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_index_site b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_index_site b |_=>false end.
Definition Yi8v:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_index_site(fst(snd(snd d))))(functions guestAst))).
Definition YbId f:=negb(memb f Yi8v).
Example index_free_checks:
forallb(YaE YbfY YbId)(functions guestAst)=true /\
forallb(YaE no_mark YbId)(functions guestAst)=true /\
excludes_site no_mark YbId YM7=true /\
keeps_local(strlit "h")YM7 && nobind(strlit "h")YM7=true /\
YbfY indexed_transactions=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiZk {F}(p pre:state 64 F):code p=Yi ->
reached YM7 p indexed_transactions pre ->FLOOKUP(locals pre)(strlit "h")=FLOOKUP(locals p)(strlit "h").
Proof.
destruct index_free_checks as(Ex & Calls & Root & Keep & Mk).
intros C R;destruct(YNI _ _ _ _ R)as[Lr|(q & s & f & args & b & ls & rt & Rq & Here & Enter & Lb)].
- exact(YiQ _ _ _ _ _ Keep Lr).
- exfalso.
assert(Cq:excludes_site no_mark YbId q=true).
{ clear -Rq C Root Calls;induction Rq;[exact Root|].
exact(YDk no_mark YbId Calls _ _ _ _(YN _ _ C _ _ Rq)H IHRq). }
assert(Fr:YbId f=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cq;
try(apply andb_true_iff in Cq;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cq;apply andb_true_iff in Cq;tauto. }
pose proof(YN _ _ C _ _ Rq)as Cs.
pose proof(Yeh YbfY YbId Ex s f args b ls rt Cs Enter Fr)as Eb.
pose proof(YaT YbfY YbId Ex b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as No.
congruence.
Qed.
End Qctv.

Module QcGR.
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
Import extra.
Import QU Qau Qctv Qan QZ Qaj QfQ QbWJ Qb8C QbWD Qgv QgQ QbaK Qgc Qf6 QgH Qgo Qdj QQ Qab Qai QabG QgT QdB Qgy Qfr Qe7 Qaf QJ QaW Qag QaS QcgG Qb16 QbWC Qcrc QgU QcVb Qaa QN QG QeF QcF Qad QcDn Qfs Qav Qae.
Import Qcm QfC QbO Qcu Qf1 Qax.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma kept_word {F}(s:state 64 F)hv ks k:kept s hv ks ->List.In k ks ->exists w,Ya s k w /\w2n hv+40<=w2n w /\w2n w<=w2n Yy.
Proof. intros K I;exact(proj1(List.Forall_forall _ _)K k I). Qed.

Example request_tail_shape:after_request_encoding=
Seq(panLang.Call(Some(None,None))(strlit "compute_requests_hash")[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")])
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 64)]);panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 72)]);Var Local(strlit "bh")])
(panLang.Return(Var Local(strlit "h")))).
Proof. vm_compute;reflexivity. Qed.

Lemma Yfy9 {F} f args q(s t:state 64 F)r:
evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(r,t) ->normal_or_return r ->
exists u,locals u=locals s /\evaluate(q,u)=(r,t).
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[r1 u1]eqn:E1.
destruct r1 as[r1|].
- injection E as <- <-.
destruct(YbI _ _ _ _ _ E1 N)as(vs & p & ls & rt & v & u & _ & _ & _ & Bad & _);discriminate Bad.
- destruct(YbI _ _ _ _ _ E1 Logic.I)as(vs & p & ls & rt & v & u & _ & _ & _ & _ & ->).
exists(set_locals(locals s)u);split;[reflexivity|exact E].
Qed.

Lemma YkJk {F}(u t:state 64 F)ret hv:Ya u(strlit "h")hv ->
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),t) ->ret=ValWord hv.
Proof.
intros H E;rewrite request_tail_shape in E.
destruct(Yfy9 _ _ _ _ _ _ E Logic.I)as(u1 & L1 & E1).
destruct(Yfy9 _ _ _ _ _ _ E1 Logic.I)as(u2 & L2 & E2).
rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2.
assert(H2:FLOOKUP(locals u2)(strlit "h")=Some(ValWord hv))by(rewrite L2,L1;exact H).
rewrite H2 in E2;destruct(_ <=? _)%N in E2;[injection E2 as <- _;reflexivity|discriminate E2].
Qed.

Example request_tail_floor_checks:YjK[]after_request_encoding=true /\YhO after_request_encoding=true /\
excludes_site YlV Yl9 after_request_encoding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yf6d input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->
(forall x,FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si) ->w2n si+96<=w2n pl ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
ret=ValWord hdr /\exists st raw,reached QG.entry_call start YavZ st /\Ya st(strlit "raw")raw /\
Ya st(strlit "h")hdr /\memory fin(hdr+n2w 24)%w=Word(raw+n2w 32)%w /\YaG(w2n hdr+40)(globals fin).
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Keys Gap Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yb56 start en M B Site)as Layout.
destruct(YeQv en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(YcSC en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YeMm p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(Yd2r en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(Yd5v en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & Bw).
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YdyX en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ye17 pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold YpN in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YbsR hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaN _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
 
destruct(Yi1U start pre lower M B Prior Saved ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Here)
as(st & hv & raw & Rst & Raw & Hst & Hpre & W24 & W32 & Kp & hp & Hhp & HpLo & HpHi).
pose proof(YiZk p pre(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site At))Next)as Hk.
unfold Ya in Hpre,Key;rewrite Hk,Key in Hpre;injection Hpre as <-.
destruct(kept_word _ _ _(strlit "txr")Kp ltac:(cbn;tauto))as(txr & Ht & TxLo & _).
unfold Ya in Ht,Dest;rewrite Dest in Ht;injection Ht as <-.
destruct(kept_word _ _ _(strlit "wr")Kp ltac:(cbn;tauto))as(wr & Hw & WrLo & _).
unfold Ya in Hw,W;rewrite W in Hw;injection Hw as <-.
set(top:=(hdr+n2w 40)%w).
assert(Top:w2n top=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot8:(hdr+n2w 24+n2w 8)%w=(hdr+n2w 32)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Tp:Ycw pre top).
{ exact(Yqm pre pre hdr top T ltac:(lia)eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(Ap:YaG(w2n top)(globals pre))by(exists hp;split;[exact Hhp|lia]).
assert(OrdA:0<n ->Yw9 start top arr).
{ intros Pos;destruct(Ord Pos)as(_ & [Le|Kx]);[lia|right;exact Kx]. }
assert(OrdS:Yw9 start top(hdr+n2w 24)%w).
{ right;intros x X;pose proof(Keys x X);lia. }
assert(Pair:YIM pre(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w)by(split;[exact W24|rewrite Slot8;exact W32]).
destruct(Yhjg input ctxt s0 k pre last top dst wd arr n mark ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Here End Ap Tp Dest ltac:(lia)Fit W HpM ReadA ReadN OrdA Bound ltac:(lia)Vpre Prior Saved OrdS ltac:(lia)ltac:(lia)Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(Yn _ _ _ _ _ _ Here Path)as Hb.
destruct(YgXn input ctxt s0 k b last top wd ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Hb CreditB Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved OrdS ltac:(lia)ltac:(lia)PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Path More))as PB.
pose proof(Yn _ _ _ _ _ _ Site PB)as Bs.
destruct(YgTl u last' top ret(path_mapped _ _ _ _ M Bs)Fl Finish)
as(base & hp2 & m & u2 & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & Lk & Keep2).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Path More)HitU)as PU.
pose proof(YexQ pre u2(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcqQ true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(YcqQ false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
destruct(kept_word _ _ _(strlit "rh")Kp ltac:(cbn;tauto))as(rh' & Hr' & RhLo & _).
unfold Ya in Hr',R;cbn[YaGG]in R;rewrite R in Hr';injection Hr' as <-.
destruct(kept_word _ _ _(strlit "bh")Kp ltac:(cbn;tauto))as(bh' & Hb' & BhLo & _).
unfold Ya in Hb',BH;cbn[YaGG]in BH;rewrite BH in Hb';injection Hb' as <-.
assert(Ru:Ya u2(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u2(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
assert(Hu2:Ya u2(strlit "h")hdr)by(unfold Ya;rewrite(Slots _(or_intror(or_intror(or_introl eq_refl))));rewrite Hk;exact Key).
pose proof(Yf6t u2 lastu base hp2 m rh bh top ret(path_mapped _ _ _ _ M Us)
(YdRY start u2 M B Us)(YdRX start u2 M B Us)
Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out2.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(YSE Ybso Yane Closed YfU Spine en u2 after_request_encoding(proj1 Me)(Yn _ _ _ _ _ _ To PU)eq_refl)as Path0.
destruct(YrI _ _ _ _ _ Path0 _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold Yx in Data;injection Data as Mem G.
split;[exact(YkJk u2 lastu ret hdr Hu2 U)|].
exists st,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|]]].
destruct Pu as(P24 & _).
split;[rewrite Mem,Out2,Keep2;[exact P24|..];lia|].
destruct request_tail_floor_checks as(Mk1 & Pu1 & No1).
assert(Fu:YaG(w2n hdr+40)(globals u2))by(exists hp2;split;[exact Hu|destruct Space;lia]).
pose proof(Yhk _ u2 lastu _ ret(YN _ _(proj1 M)_ _ Us)Mk1 Pu1 No1 Fu U)as Fl2.
rewrite G;exact Fl2.
Qed.
End QcGR.

Module QdtQ.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ QbI6 QbCj QiM.
Import QbNg.
Theorem Yk9I input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,(exists raw,memory b pl=Word raw /\w2n YF<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si) /\reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,Yo(YcA start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\YbSa b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & RawC & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
fold si in RawC;fold pl in RawC.
assert(GapRaw:w2n((base+n2w 62)+n2w 32)%w+27<=w2n si)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact Gap).
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(RawFront:w2n YF<=w2n((base+n2w 62)+n2w 32)%w).
{ rewrite <-WORD_ADD_ASSOC,word_add_n2w,Yq by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exists(base+n2w 62)%w;split;[rewrite MemB,Saved by lia;exact RawC|exact(conj RawFront GapRaw)]|];split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(YdBl input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists(w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(YbAJ c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QdtQ.

Module QdtR.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A QbI6 Qb8B QaML QboW Qay1 Qnk QaDh QatJ.
Import Qa1N QdtQ.
Theorem YhER input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl raw,Ya u(strlit "si")si /\memory u si=Word pl /\memory u pl=Word raw /\w2n YF<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Yk9I input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & (raw & RawB & GapR) & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
pose proof(YbAJ b db si arr fin count lo ltac:(lia)Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(Ye60 db u si arr Yc3 Yc2 out
count m lo(w2n si) (w2n fin)Yec
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(Yaln finish u Code Route)as Equal;subst finish.
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,raw;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[rewrite Keep by lia;exact RawB|exact GapR].
Qed.
End QdtR.

Module Qb3t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Import Qax QbB QJp QaU QG QJY QcrW Qfl Qa1N QdtR Qa2T QaVV.
Import SourceSemantics Parameters.
Import QaZ Qaa QbH Qam QQ Qau Qaj QU.
Import lemmas.
Import Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YeQu(p:prog 64):=match p with
| DecCall _ _ f _ _=>bool_decide(f=strlit "payload_header") |_=>false end.
Example payload_binding_unique_check:
forallb(YaE YeQu YdJT)(functions guestAst)=true /\
YeS(fun p=>negb(separated YeQu YdJT p))QG.entry_call=[] /\
YeQu Yyk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YddQ {F}(start s t:state 64 F):
code start=Yi ->reached QG.entry_call start Yyk s ->
reached QG.entry_call start Yyk t ->s=t.
Proof.
intros C A B;destruct payload_binding_unique_check as(Closed & Static & Mark).
exact(YaeN _ _ Closed QG.entry_call start Yyk s t C Static Mark A B).
Qed.

 
Theorem YexI input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
forall si pl,Ya h(strlit "si")si ->memory h si=Word pl ->
exists raw,memory h pl=Word raw /\w2n YF<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Root si pl Si Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & Reach & Route).
destruct(YaOH input ctxt s0 k st D Reach)
as(si' & pl' & fin & key & Si' & Pl & Obj' & _ & _ & _ & _ & _ & Desc).
destruct Desc as(Size & arr & n & Pa & Nu & N & _).
destruct(YaBw st h pl' arr n(YN _ _ C _ _ Reach)Pl Pa Nu ltac:(lia)Route)
as(_ & Mem & _ & _ & _ & Loc).
destruct(YhER input ctxt s0 k st D Reach)as(si2 & pl2 & raw & S2 & O2 & R2 & G2).
unfold Ya in Si,S2;rewrite Loc,S2 in Si;injection Si as ->.
rewrite Mem,O2 in Obj;injection Obj as ->.
exists raw;rewrite Mem;exact(conj R2 G2).
Qed.
End Qb3t.

Module QaLR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcw Qax Qd9 QdC Qdq QiM Qih.
Import Qgq Qgs Qg9 QboZ Qb8T Qb2f QcgQ QbCq Qb8V Qbv6 Qa2T QbWU Qctv QcGR Qey Qb3t QciF Qbi Qfl QaP Qao QfH Qaa QabG Qaj Qau Qan Qb8U QeY.
Import Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import QaB Qas7 QhD QO4 QcE Qc7 QabV Qci Qbu Qd5 QaJ QaY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Local Definition YbHM(p:prog 64):=forall F(s caller:state 64 F),
code s=Yi ->reached p s YoP caller ->
FLOOKUP(locals caller)(strlit "hdr")=FLOOKUP(locals s)(strlit "hdr").
Local Lemma Yi1p p q:excludes_site ProofBatch0060.QboZ.YbYG YUQ p=true ->
keeps_local(strlit "hdr")p=true ->YbHM q ->YbHM(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaT _ _ ProofBatch0060.QboZ.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);exact(YeV _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma Yi1h key sh f args q:YUQ f=true ->key<>strlit "hdr" ->
YbHM q ->YbHM(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ ProofBatch0060.QboZ.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaT _ _ ProofBatch0060.QboZ.outside_constructor _ _ _ _(Ye5 _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma Yi1l key sh exp q:key<>strlit "hdr" ->YbHM q ->YbHM(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(Ye5 _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YiFs:YbHM constructor_tail.
Proof.
assert(Stop:YbHM Yzu)by(intros F s caller C Path;rewrite(YcPN s caller C Path);reflexivity).
repeat first[exact Stop|apply Yi1p;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply Yi1h;[vm_compute;reflexivity|discriminate|]|apply Yi1l;[discriminate|]].
Qed.

Local Lemma environment_route:Ya32 Ya0T Yo0 Yzu.
Proof. unfold Ya0T;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]]. Qed.
Local Example environment_header_slot:slot_route(strlit "hdr")Y0E Yall=true.
Proof. vm_compute;reflexivity. Qed.

 
Local Definition heads:=match YbGg with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:YbGg=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq Yfkv Ydjw)))).
Proof. vm_compute. reflexivity. Qed.

Lemma YiCu {F}(s t:state 64 F):mapped s ->evaluate(YafQ,s)=(None,t) ->locals t=locals s.
Proof.
intros M E;unfold YafQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
reflexivity.
Qed.

Lemma YbGi {F}(s t:state 64 F)off e q be:off<120 ->mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->
evaluate(Seq(panLang.Store(be_address off)e)q,s)=(None,t) ->
exists u,evaluate(q,u)=(None,t) /\mapped u /\locals u=locals s /\globals u=globals s /\
forall a,w2n a+8<=w2n be ->memory u a=memory s a.
Proof.
intros K M B Fit Run;destruct(Ya3 _ _ _ _ Run)as(u & S & R).
destruct(YfUn off e K F s u be M B Fit S)as(G & W).
exists u;split;[exact R|split;[exact(YP _ _ _ _ S M)|split;[exact(proj1(Ybi _ _ _ _ S))|exact(conj G W)]]].
Qed.

Theorem YiCx {F}(s t:state 64 F)hp fp sp hdr key:mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "hdr")hdr ->w2n hdr+32<=w2n hp ->memory s(hdr+n2w 24)%w=Word key ->
evaluate(before_mark(Ylj "execute_block")Yo0,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\memory t(hp+n2w 32)%w=Word key.
Proof.
intros M P O H Low K Run.
change(evaluate(Seq panLang.Skip(Seq YafQ(Seq Yeh9 YbGg)),s)=(None,t))in Run.
destruct(Ya3 _ _ _ _ Run)as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(Ya3 _ _ _ _ R)as(b & Alloc & Rest).
destruct(Ya3 _ _ _ _ Rest)as(c & Clear & Writes).
destruct(Yeq6 s b hp fp sp M P O Alloc)as(B & _ & _ & Fit & Mem).
pose proof(YiCu s b M Alloc)as Lb.
assert(Mb:=YP _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yaa hp(n2w 120)));lia).
pose proof(YP _ _ _ _ Clear Mb)as Mc.
destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(Y2T b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G & W).
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord hp));rewrite G;exact B).
assert(Kc:forall a,w2n a+8<=w2n hp ->memory(set_locals(locals b)mid)a=memory s a).
{ intros a L;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia]. }
rewrite prefix_shape in Writes.
destruct(YbGi _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & K1).
destruct(YbGi _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2 & W2 & M2 & L2 & G2 & K2).
destruct(YbGi _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3 & W3 & M3 & L3 & G3 & K3).
destruct(YbGi _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4 & W4 & M4 & L4 & G4 & K4).
assert(Slot:w2n(hdr+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
apply(YhJt d4 t hp hdr key M4);[rewrite G4,G3,G2,G1;exact Bc|unfold Ya;rewrite L4,L3,L2,L1;change(FLOOKUP(locals b)(strlit "hdr")=Some(ValWord hdr));rewrite Lb;exact H|exact Room| |exact W4].
rewrite K4,K3,K2,K1,Kc by exact Slot;exact K.
Qed.

Import Qai.
Theorem YerG input ctxt s0 k before lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start YoP before ->
exists st raw be hdr,reached QG.entry_call start YavZ st /\Ya st(strlit "raw")raw /\
Ya st(strlit "h")hdr /\Ya before(strlit "hdr")hdr /\
FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\memory before(be+n2w 32)%w=Word(raw+n2w 32)%w /\
w2n YF<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n hdr /\YaG(w2n hdr+40)(globals before).
Proof.
intros D start Prior Saved Cut A.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yc3R start before(proj1 M)A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(YaJe start en(proj1 M)En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(Ybf4 input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(YdyL input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(Yf6d input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(YaH _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(YdOQ start st(proj1 M)Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YaJe start en3(proj1 M)En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(YddQ start h3 h2(proj1 M)To3 To2)as ->.
destruct(YpR h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YexI input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaG(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YerK start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(Ya7M start v YnQ M Base(YGk _ _ D)eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(Ydur input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor
(ex_intro _ ws(conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(YerM start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(YaG2 start env lower M Base Prior Saved E ltac:(pose proof(YaH _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t & Path & Tail).
pose proof(Yd3 _ _ _ _ _ Path)as At.
pose proof(YcPN t before(YN _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last & Run & Mg).
assert(Hb:Ya before(strlit "hdr")hdr).
{ unfold Ya;rewrite(YiFs _ resumed before(YN _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(He:Ya env(strlit "hdr")hdr).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 env Yzu before)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Steps).
assert(Sk':evaluate(panLang.Skip,env)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,env)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
pose proof(Yre _ _ _ _ _ _ _ U' environment_header_slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Me))Steps)as Slots.
unfold Ya in *;rewrite <-(Yam5 _ _ _ _ _ Alloc),<-Slots;exact Hb. }
destruct(YiCx env last hp fp sp hdr _ Me P O He ltac:(lia)Kenv Run)as(Be & Cell).
exists st,raw,hp,hdr;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hb|]]]].
rewrite <-(f_equal fst Mg:memory last=memory before),<-(f_equal snd Mg:globals last=globals before).
refine(conj Be(conj Cell(conj FrontRaw(conj RawBound _))));rewrite(f_equal snd Mg:globals last=globals before);exact Ab.
Qed.
End QaLR.

Module Qbzz.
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
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOe QaM.
Import Qfo Qt2 Qah QU Qaf.
Section Prefix.
Variables(mark:prog 64->bool) (allow:funname->bool).
Fixpoint normal_prefix_effects(p:prog 64):bool:=if mark p then true else match p with
|Seq a b=>effect_body YawI(fun _ _=>false)allow a &&normal_prefix_effects b
|Dec _ _ _ b=>normal_prefix_effects b
|DecCall _ _ f _ b=>allow f &&normal_prefix_effects b
|_=>false end.
Theorem YgsN {F} root(start:state 64 F)addr target u p s:
code start=Yi ->YaKn root start addr allow ->caller_path mark target u p s ->
reached root start p s ->normal_prefix_effects p=true ->memory u addr=memory s addr.
Proof.
intros C Calls Path;induction Path;intros Site Check;[reflexivity|..].
all:cbn[normal_prefix_effects]in Check;rewrite H in Check.
- apply IHPath;[eapply reached_child;[exact Site|apply dec_run;eassumption]|exact Check].
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H0))B).
exact(YaGb _ start addr C YawI(fun _ _=>false)allow Calls
(Yb29 _ start addr)ltac:(intros;discriminate)_ A _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))H0 Logic.I).
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3))B).
pose proof H0 as(vs & Args & Look & Tick);rewrite(YN _ _ C _ _ Site)in Look.
exact(Calls _ _ _ _ _ A Look _ _ _(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ H0))H1).
Qed.
End Prefix.
End Qbzz.

Module QaQw.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaHS QdS Qbs QcE QZ.
Definition Yp2(balance:bool):=Yh(if balance then guestFn_set_account_balance else guestFn_increment_nonce).
Definition Yc8R(balance:bool):N:=if balance then 8 else 0.
Definition Ye6b(balance:bool):exp 64:=if balance then Var Local(strlit "amount")else
Op asm.Add[panLang.Load One(increment(strlit "a")(n2w 0));Const(n2w 1)].
Definition Yg38 balance:=Store(increment(strlit "a")(n2w(Yc8R balance)))(Ye6b balance).
Definition YcAZ balance:=Seq YW4(Seq(Yg38 balance)Ywb).
Example sender_edit_shape balance:Yp2 balance=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](YcAZ balance).
Proof. destruct balance;reflexivity. Qed.

Lemma Yg1c {F}(s:state 64 F)op args v:
eval s(Op op args)=Some v ->N.of_nat(List.length(flatten v))=1.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _)as[ws|];[|discriminate].
destruct(list.EVERY _ _)eqn:E;[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[intros[= <-];reflexivity|discriminate].
Qed.
Definition YbkM {F}(s:state 64 F)balance:=balance=true ->forall v,
FLOOKUP(locals s)(strlit "amount")=Some v ->N.of_nat(List.length(flatten v))<=4.
End QaQw.

Module Qa8q.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaHS QdS Qbs QcE QZ.
Import QcG QaQw Qct QcI Qd8 Qlb Qao Qax Qdg Qe4 Qaa Qac.
Import Qch Qaf QG.
Import list.
Definition YdiQ(p:prog 64):=match p with
|DecCall _ _ f _(Seq(Call _ cp _)(Seq(Store _(Var Local k))_))=>
bool_decide(f=strlit "get_account" /\cp=strlit "acct_copy" /\k=strlit "amount")
|_=>false end.
Definition Yfst(f:funname):=bool_decide(f=strlit "set_account_balance").
Example balance_set_tree:
forallb(YqF YdiQ Yfst)(functions guestAst)=true /\
forallb(YaE(YhI YdiQ(fun _=>false))(fun _=>true))(functions guestAst)=true /\
YdiQ(Yp2 true)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yb7F {F}(start en:state 64 F)balance:
code start=Yi ->reached QG.entry_call start(Yp2 balance)en ->YbkM en balance.
Proof.
intros C At -> v V;destruct balance_set_tree as(Decl & Parents & Tag).
destruct(Ygb YdiQ(fun _=>false)Yfst Decl Parents QG.entry_call start en(Yp2 true)C eq_refl eq_refl At Tag)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vs & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "set_account_balance")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(Yp2 true,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:G in Look;[|discriminate Look].
apply Bool.andb_true_iff in G as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? addr ? ? As Ts];subst;inversion Ts as[|? amount ? ? Ty Nil];subst;inversion Nil;subst.
injection Look as <- _;change(FLOOKUP(FUPDATE_LIST FEMPTY[(strlit "addr",addr);(strlit "amount",amount)])(strlit "amount")=Some v)in V.
change(Some amount=Some v)in V;injection V as <-.
assert(Shape:shape_of amount=Comb[One;One;One;One])by(exact(eq_sym Ty)).
pose proof(length_flatten_eq_size_of_shape amount ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity.
Qed.
End Qa8q.

Module QbOF.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QOe Qc2 Qbzr QaZ QbH.




Definition Yhii(balance:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(Dec k _ _ _) =>negb balance &&bool_decide(f=strlit "increment_nonce" /\k=strlit "bal")
|Seq(Call _ f _)(Seq Skip(DecCall k _ g _ _))=>balance &&bool_decide(f=strlit "set_account_balance" /\k=strlit "te" /\g=strlit "te_new")
|_=>false end.
Definition Ylza:=match first_before(Yhii true)YNC Qc2.launch_tail with Some p=>p|None=>Skip end.
Definition YdcO(balance:bool):=if balance then Ylza else Qc2.launch_tail.
Definition YfoY(balance:bool):=match YdcO balance with Seq _ q=>q|_=>Skip end.
End QbOF.

Module QaWX.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import Qayk Qdg QcI QaD QeH.
Import Qac QaUu QbtJ QanT Qei.
Local Opaque guestAst YbZ.
Definition YiuJ(f:funname):=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
End QaWX.

Module QbXY.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qt2 QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL QZ.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qfo Qad Qbu Qdb.
Import QbXH QpY QcT QaJd.
Import QaQw Qa8q Q8d.
Local Abbreviation lookup:=(Yh guestFn_get_account).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QbOF Qbs Qac QaY QaWX.
Definition Yk6H {F}(en:state 64 F)balance bo off:=
(forall q u field holder tab key z v,reached(Yp2 balance)en lookup q ->reached lookup q setter u ->Yd81 field ->
YDl u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),z) ->
memory z(bo+n2w off)%w=memory u(bo+n2w off)%w) /\
(forall mid,reached(Yp2 balance)en Ywb mid ->YaKn Ywb mid(bo+n2w off)%w YiuJ).
Definition YlVG {F}(start:state 64 F)bo off balance:=forall s en,
reached QG.entry_call start(YdcO balance)s ->
reached(YdcO balance)s(Yp2 balance)en ->Yk6H en balance bo off.
End QbXY.

Module QcZG.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Q3L Qn0 QDT Qan QbY Qjr.
Example ordinary_init_exclusion:
forallb(YaE YbK2 before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b(s dest:state 64 F)p:
code s=Yi ->YbK2(Seq a b)=false ->excludes_site YbK2 before_digit_output_calls a=true ->YbK2 p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qdj QiO Qad.
Theorem YgvO {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yg3=Some(ValWord(n2w 0)) ->
reached QG.entry_call s(YdF false)u ->
YbY u Yc3 Yc2 YF /\
exists ws,Yo(YcA s)ws /\FLOOKUP(globals u)Yg3=Some(ValWord ws).
Proof.
intros M Base Zero Path;set(p:=YdF false)in *.
assert(Mark:YbK2 p=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(before_ordinary_workspaces Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Yaaj entry a b c M Base Mem Sha Sponge p u T3)as Layout.
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_ordinary_workspaces(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_ordinary_workspaces(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_ordinary_workspaces Yab2 _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YbnZ _ _ None Ma(Yyi entry a M Base Mem)Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),
(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
split;[exact Layout|exists ws;split;[|exact(Stable p u T6)]].
change(evaluate(mpt_ssz_start,c)=(None,d))in Ssz;change(evaluate(YBP,d)=(None,e))in Mpt.
assert(Eentry:entry=set_locals FEMPTY(dec_clock s))by reflexivity;unfold YcA;rewrite <-Eentry;cbn[List.fold_left];rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
Qed.
End QcZG.

Module Qanm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qn0 QN QT Qab Qaa Qaj Qau QU Q3a Qam Qtm Q3U Q7w QSN Qci Q7h Qbu QOe QaM Q3b QA9 Qkg QRv QaN Qai Qae Qad Q4E Qat Qag Qdq Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").
Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price(YdF false)=Some YB1 /\
spine_slot price(strlit "sender")sender_body=true /\
Ylk validation(before_mark price Ya1W)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QcZG Qih QiM.
Theorem YjUs input ctxt s0 k m p lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
Yho start pl ->w2n YF<=w2n pl ->
exists alloc key,caller_path mark YB1 alloc(YdF false)m /\
Yo alloc key /\Ya p(strlit "sender")key /\
forall a,w2n pl<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path Digit Sponge.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(Yzh mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YQm price YfP p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yc8S _ _(path_mapped _ _ _ _ M Ra)Edge
(fun hp=>Yc8N start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(YBr _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YaKN _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Ya1W post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfW _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YcEW).
pose proof(Yf6 _ Env _ Read _ _ _(proj1(path_mapped _ _ _ _ M Post))Before)as Kept.
destruct(YgvO start m M Base(YGk _ _ D)At)as(_ & ws & Hpws & W).
pose proof(reached_child _ _ _ _ _ _ A Edge)as Into.
assert(Stable:forall cmd u,reached sender_body(set_var(strlit "sender")v(set_locals(locals alloc)z))cmd u ->FLOOKUP(globals u)Yg3=Some(ValWord ws)).
{ intros cmd u Visit. rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ At)
(eq_refl:keeps_key Yg3 YJm(YdF false)=true)
(Yn _ _ _ _ _ _ Into Visit))). exact W. }
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros a Above Below.
destruct(Yc6z start _ post lower hp key a ws M Base U P Rb Run
ltac:(pose proof(YaH _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)Below
ltac:(specialize(Digit ws Hpws);lia)Stable)as(_ & Word).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post),Word,Mem;reflexivity.
Qed.

Import QYv QLu QiK QbX Qas Qem QpB QgA QnZ Qb7 QdT QaF QZ QY QPk.
Theorem Ygvq input ctxt s0 k first m p lower bs pl rows n bo arr cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
Yho start pl ->w2n YF<=w2n pl ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
Ybvk bo arr pl rows n bs cells m ->(exists c,cells c) ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off[48;56] ->Yj p pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj p bo off=Yj m bo off).
Proof.
intros D start U P At Cut Path Digit Sponge Mf Seed Inv Fresh(c & C)Bs Ptr Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
destruct(YjUs input ctxt s0 k m p lower pl D U P At Cut Path Digit Sponge)
as(alloc & key & Head & Hp & Sender & Word).
destruct(Fresh c C)as(tx & log & buf & dir & floor & Fl & Buf & Al & Tx & Group & Scan).
destruct(ordinary_sender_allocation_cells start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap C)as(PlWords & BoWords).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap)as(G & _).
destruct G as(h & os & fs & Heap & _ & _ & _ & Fit & _).
unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
destruct Inv as((_h & sk & hdr & tab & _ & _ & _ & Order & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
split;intros off I;[rewrite <-(PlWords off I)|rewrite <-(BoWords off I)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Word;
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qanm.

Module QcZH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh.
Import Q4h.
Import Q56 Qfb.
Import Qaac Q0m QZX.
Import QVE Q4g.
Lemma YjMP {F}(s t:state 64 F):
Ya s YLQ(n2w 0) ->Ya s(strlit "nal")(n2w 0) ->evaluate(YWa,s)=(None,t) ->t=s.
Proof.
intros I Nal;change(evaluate(While Ybt4 YLX,s)=(None,t) ->t=s).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(YeFY s 0 0 eq_refl eq_refl ltac:(lia)ltac:(vm_compute;reflexivity)I Nal);intros[= <-];reflexivity.
Qed.
End QcZH.

Module QaTd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Definition Yhtz:=Ydv[strlit "tx_has_access_list"].
Example access_flag_keeps_heap:forallb(entry_ok(strlit "heap_ptr")Yhtz)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfeT {F}(start last:state 64 F)array:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yop last ->
Yo last array ->exists te,Ya last(strlit "te")te /\w2n te+200<=w2n array.
Proof.
intros M Base At H;destruct environment_to_addresses as(U & Spine & Frame).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)At)as(en & Site & b & u & [= <-] & Edge & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YoS _ _ _ _ _ _ _ _ en u U(proj1 Me)Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Call & ->).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(proj1 Me)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdHp st z ret(proj1 Me)Call)as(te & Ptr & -> & Next & Room)end.
destruct(YcDY start en Yeo M Base eq_refl Site)as(h & Hp & _ & Fit & _).
change(Yo en te)in Ptr;unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 Me)).
exists te;split;[unfold Ya;rewrite(Yre YcPw(Yfy "al_addrs")YamL Yop(strlit "te")bound last(proj2 U)Frame Cb Tail);apply YaS|].
pose proof(YxG YcPw(Yfy "al_addrs") (Yfy "al_addrs")YamL Yop bound last(proj2 U)Spine Cb Tail)as Pre.
destruct(YfW _ _ _ _ _ Pre)as(endstate & Run & Eq).
pose proof(Yao _ _ access_flag_keeps_heap(before_mark(Yfy "al_addrs")YamL,bound)Cb eq_refl _ _ Run)as G.
pose proof(f_equal snd Eq)as Gl;change(globals endstate=globals last)in Gl;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in G.
unfold Yo in H,Next;rewrite Gl,H,Next in G;injection G as ->;exact Room.
Qed.
End QaTd.

Module QcGS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh.
Import Q4h.
Import Q56 Qfb.
Import Qaac Q0m QZX.
Import Qf1 QcZH QaTd.
Definition YlVv {F}(start:state 64 F):=forall s array,
reached QG.entry_call start Yop s ->Yo s array ->
exists n be key,Ya s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key /\w2n key+27<=w2n array /\
(0<n -> exists tx records,Ya s(strlit "tx")tx /\Y24 s tx records array array n).
End QcGS.

Module QaKf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QaP.
Import QVE QZW QZX Qbd QaZ QJ Qbz Qae Qad.
Local Opaque evaluate.

 
Definition YaB5 {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=
forall j,j<n ->exists k,memory s(Ygh records(n2w j)24)=panSem.Word k /\P k.
Definition Ybgv {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=
forall j,j<count ->exists k,memory s(Ygh array(n2w j)8)=panSem.Word k /\P k.

Lemma YgfF {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):
Y24 s tx records array tab n ->YaB5 s records n P ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->YaB5 t records n P.
Proof.
intros(_ & _ & Rows)K Keep j J;destruct(K j J)as(k & M & Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.

Lemma YgfG {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):
w2n array+(j+1)*8<=w2n tab ->Ybgv s array j P ->P key ->
memory t(Ygh array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>Ygh array(n2w j)8 ->memory t cell=memory s cell) ->
Ybgv t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(Ybbu array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k & V & K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(Ybbu array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.

Theorem Yjnk {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):
Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->
Y24 s tx records array tab n ->YaB5 s records n P ->Ybgv s array(j+1)P ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(YLX,s)=(None,t) ->
YaB5 t records n P /\Ybgv t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(Yd8X s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Put & Tail);destruct(Ya3 _ _ _ _ Tail)as(z & Bump & Next).
destruct(YcU _ _ _ _ Bump)as(w & _ & ->);destruct(YcU _ _ _ _ Next)as(w2 & _ & ->).
destruct(KR j J)as(key & Cell & Pk).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yav;[discriminate|exact A]).
assert(Ie:Ya en YLQ(n2w j))by(apply Yav;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Ygh records(n2w j)24))by apply YaS.
assert(Dst:eval en Y5T=Some(ValWord(Ygh array(n2w(j+1))8))).
{ cbn[Y5T eval extra.OPT_MMAP];rewrite Ae,(Ybc en _ _ _ Ie),word_add_n2w.
unfold Ygh;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybc en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(W & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybbu in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(YgfF s u tx records array tab n P(conj C(conj Low All))KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(YgfG s u tab array(j+1)key P ltac:(lia)KS Pk W Frame).
Qed.

Theorem Yjnh {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),
Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->
Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ Ya s(strlit "tx")tx /\Y24 s tx records array tab n /\YaB5 s records n P) ->
YaFU s tab array(j+1) ->Ybgv s array(j+1)P ->
evaluate(YWa,s)=(None,t) ->YaFU t tab array(n+1) /\Ybgv t array(n+1)P.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While Ybt4 YLX,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YeFY s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as <-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T & Rows & KR)];[lia|].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YLX,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ YLX eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(YfnV(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru & Bu & Iu).
destruct(Yjnk(dec_clock s)u tx records array tab n j P T A I Rows KR OldK Lt Room Row)as(KRu & KSu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaP.Ybl(strlit "tx")YLX eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaP.Ybl(strlit "al_addrs")YLX eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaP.Ybl(strlit "nal")YLX eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
replace(j+2)with(j+1+1)in Bu,KSu by lia.
exact(IH(clock u)ltac:(lia) (j+1)u eq_refl t Au Iu Nu ltac:(lia)Room(or_intror(conj Tu(conj Ru KRu)))Bu KSu Run).
Qed.

 
Theorem Yjni {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ Ya s(strlit "tx")tx /\Y24 s tx records array tab n /\YaB5 s records n P) ->
follows_route YaL6 Y7a s YA2 t ->
YaFU t tab array(n+1) /\Ybgv t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(YbeM,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(YfYJ s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(W0 & Keep).
assert(Z0:Ygh array(n2w 0)8=array)by(unfold Ygh;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:Ybgv u array 1 P).
{ apply(YgfG s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a)by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/ Ya u(strlit "tx")tx /\Y24 u tx records array tab n /\YaB5 u records n P).
{ destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
destruct(Ybi _ _ _ _ Put)as(Lu & _).
split;[unfold Ya;rewrite Lu;exact T|split;[exact(YemL s u tx records array tab n Rs Below)|exact(YgfF s u tx records array tab n P Rs KR Below)]]. }
destruct(Ybi _ _ _ _ Put)as(Lu & _).
inversion D1;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _ =>cbn[eval]in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _ =>cbn[eval]in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YWa,?st)=(None,?last) |- _ =>
apply(Yjnh tx records array tab n P 0 st last);
[apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaS|
apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|
apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E]end.
destruct Ru as[Zr|(T & Rs & KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply Yav;[discriminate|apply Yav;[discriminate|exact T]].
Qed.

Theorem YgfE {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
code s=Yi ->Yo s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->
Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->
w2n(Yaa array(n2w((n+1)*8)))<=w2n tab ->
(n=0 \/ Ya s(strlit "tx")tx /\Y24 s tx records array tab n /\YaB5 s records n P) ->
follows_route(binding_tail::YaL6)Yop s YA2 t ->
YaFU t tab array(n+1) /\Ybgv t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows(q & u & [= <-] & Edge & Path).
destruct(Ybba s u array n C H Fit Nl Small Edge)as(A & Room & Limit & Mem & G & L).
apply(Yjni u t tx records array tab n be key P);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
split;[unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold Y24 in *;rewrite Mem;exact Rs|unfold YaB5 in *;rewrite Mem;exact KR]].
Qed.

Import QG Qaa Qaf QQ Qf1 QcGS Qan.
Import Parameters.

 



Lemma YimO {F}(s:state 64 F)tx records array tab tab' n:
Y24 s tx records array tab n ->w2n tab<=w2n tab' ->Y24 s tx records array tab' n.
Proof.
intros(C & Low & Rows)Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B & k & K & L);split;[exact B|exists k;split;[exact K|lia]].
Qed.

 
End QaKf.

Module QcGT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh.
Import Q4h.
Import Q56 Qfb.
Import Qaac Q0m QZX.

Import QcGS.
Import QaHR.
Definition YlVu {F}(start:state 64 F):=forall s tx n,
reached QG.entry_call start Yop s ->Ya s(strlit "tx")tx ->
Ya s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->
YanQ s tx /\Yj s tx 216=panSem.Word(n2w n).
End QcGT.

Module QaTO.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbd QY QPi Qak QaZ Qbz QcJ QdB QbN QJ2 QaHR QcGT.
Definition YbS6:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0)))
(Assign Local(strlit "nal")(YkL(strlit "tx")216))Skip.
Definition Yhty:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq YbS6 Yop).
Definition Yjbc:=Dec(strlit "nal")One(panLang.Const(n2w 0))Yhty.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](Yfy "al_addrs")Yjbc Yop.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhsT {F} key body(s t:state 64 F):
child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _(panLang.Const _) = _ |- _=>injection H as <- end;reflexivity. Qed.
Theorem YkrB {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start Yop s ->
Ya s(strlit "nal")(n2w 0) \/ exists tx n,Ya s(strlit "tx")tx /\Ya s(strlit "nal")n /\Yj s tx 216=panSem.Word n.
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(YN _ _ C _ _ Seen)as Ce.
pose proof(YhsT _ _ _ _ D)as ->.
destruct(YoS _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi)Call)as(pc & ls & rt & val & z & _ & _ & ->).
assert(Ne:YbS6<>Yop)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcAM YbS6 Yop _ _ Ne Edge)as Run.
unfold YbS6 in Run;destruct(YpI _ _ _ _ Run)as[(w & _ & _ & SetRun)| ->].
- destruct(YcU _ _ _ _ SetRun)as(v & Read & ->);destruct(Yhm _ _ _ Read)as(n & ->).
destruct(YJV _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaS|exact Cell]].
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaTO.

Module QaTe.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbd QY QPi Qak QaZ Qbz QcJ QdB QbN QJ2 QaHR QcGT.

Import Qad Q0w Qg1 Q38 Qaw Qae Q0m QaTO.
Lemma YdTZ p j:16<=w2n(YkF p j) ->
w2n(Ygh p j 24)+16=w2n(YkF p j).
Proof.
intro H;assert(E:Ygh p j 24=(YkF p j-n2w 16)%w)by(unfold Ygh,YkF;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem Yjwz {F}(s:state 64 F)tx n array:
YanQ s tx ->Yo s array ->Yj s tx 216=panSem.Word n ->0<w2n n ->
exists p,Yj s tx 208=panSem.Word p /\w2n(tx+n2w 208)%w+8<=w2n array /\
w2n n<=123032918 /\forall j,w2n j<w2n n ->w2n(Ygh p j 24)+8<=w2n array.
Proof.
intros(p & count & ws & Addr & Number & _ & _ & _ & (hp & fp & sp & (H & _) & (_ & Top & _) & TxFit & End) & Low)Hp Num Pos.
rewrite Num in Number;injection Number as <-.
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases(w2n n)123032918)as[Yes|Big];[exact Yes|].
pose proof(End(n2w 0)Pos)as First.
pose proof(End(n2w 123032918)Big)as TooFar.
assert(Step:YkF p(n2w 123032918)=(YkF p(n2w 0)+n2w 2952790032)%w)
by(unfold YkF;stack_removeProof.wring).
rewrite Step,Yq in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite Yq by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(YdTZ p j ltac:(lia));lia.
Qed.
End QaTe.

Module Qan4.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qae Qat QcN QhJ Qa2 QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN.
Import Q53.
Import QboB Qdl QfZ QnG Qbc Qg1 ProtectedGlobal QaP QU Qd3.
Import Qb17 Q38 Qafq QbU.
Import QbR0 QbNl QaHR Qmb.
Import Qb8D QlL.
Import QaTe QaKf.

 
Definition Yagx {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
YanQ s tx /\forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->YaB5 s p(w2n n)P.

Lemma YdTU {F}(s:state 64 F)tx p n j:
YanQ s tx ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->j<w2n n ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp /\
w2n tx+384<=w2n(Ygh p(n2w j)24) /\w2n(Ygh p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' & n' & ws & B & Count & _ & _ & _ & (hp & fp & sp & Ptr & Ok & _ & Region) & Above)P N J.
rewrite P in B;injection B as <-;rewrite N in Count;injection Count as <-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(YdTZ p(n2w j)ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.







Lemma Yg0m {F}(s t:state 64 F)tx P:Yx t=Yx s ->
Yagx s tx P ->Yagx t tx P.
Proof.
intros MG(L & K);split;[exact(YkXX s t tx MG L)|].
unfold YaB5,Yj in *;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End Qan4.

Module Qctw.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qt2 QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL QZ.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qfo Qad Qbu Qdb.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Import QbJR.
Import Qc2 Qbps Qbzz QOe Qkg.
Definition YjNQ(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
End Qctw.

Module QciG.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QZ QbOF QEz QBy QOb QaY.
Definition Ybeo(p:prog 64):=match p with
|DecCall k _ f[] (Seq(Store _(Var Local n))_)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender")
|_=>false end.
Example environment_after_block:
forallb(cut_entry Yid Ybeo Yvo)(functions guestAst)=true /\
Ye0 Yid Ybeo Yvo QG.entry_call=true /\
Ye0 Yid Ybeo Yvo Yeo=false /\
forallb(YaE Ybeo Qct.writer_family)(functions guestAst)=true /\
excludes_site Ybeo Qct.writer_family YtI=true /\
forallb(YaE Ybeo YMV)(functions guestAst)=true /\excludes_site Ybeo YMV YpV=true /\
Ybeo Yaq=false /\Ybeo(Seq YpV YrY)=false /\Ybeo Yeo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QciG.

Module QbOG.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YbBx:=match record_store_prefix 6(strlit "te")200 YNC YamL with Some q=>q|None=>Skip end.
Example environment_count_cut:
record_store_prefix 6(strlit "te")200 YNC YamL=Some YbBx /\
first_before(Yfy "al_addrs")YNC YbBx=Some Yop /\
normal_prefix_effects(Yfy "al_addrs")(returning_tree(fun _=>false)8)YbBx=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbOG.

Module QaQx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ Qn0 Qaa QU Qam Qtm QSN QOe Qkg QaM QaZ Qd5 QBb QqT Qanm Qih Qan QaN Qai Qaw QaHR QaKf Qan4 Qg1 QQ QN QT Qau QY Q38 Qaj Qab Qad QZ QOu Qoa.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Definition YgfH {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->YaB5 s p(w2n n)P.







 



 
End QaQx.

Module QaMX.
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
Import Qax Qbi Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 Qbz Qae QbL Qav.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qbk Q4S Qlb Qct QcI Qdg Qd8.
Import QsU Qvc QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qx7 Qxk Qbrk Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qad.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Import QbJR.

Import QaQw Qa8q Q8d.
Import Qbs Qac QaWX.
Import QbXY.

Import Qc2 Qbzr QaZ QbH.
Import QbOF QBy QOb QaY.
Import Qab QQ Qat Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX Qam.
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Import Base.
Import QfI Qag Qcv QJ QT QN.
Import Qaf.
Import Qfo.
Import Qei Qax.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qao Qch Qcl QaQ Qeh QG Qam.
Import QcR QhL.
Import QhG QaU QfD Qc2.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw QhD QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Import QKr Qev Qd4 QfL Qh6 QfJ Qda Qf4 QaI Qco Qwl QaO QkX Qc9 QZ Qdk QkA.
Import QamH.
Import QaM Qbu QJ Qag.
Import Qfo Qt2 Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ Qn0 Qaa QU Qam Qtm QSN QaM QaZ Qd5 QBb QqT Qanm Qih Qan QaN Qai Qaw QaHR QaKf Qan4 Qg1 QQ QN QT Qau QY Q38 Qaj Qab Qad QZ QOu Qoa.
Import Qctw QbOF QbXY QciG QbOG QbJR Qbps Qbne Qbs QBy Qci Qbzz QaQx.
Import QEz QZX QQM QOe Qkg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YCy:=Yfy "al_addrs".
Example array_cut_shapes:
first_before YjNQ YCy YfoN=Some Qc2.launch_tail /\
first_before(Yhii true)YCy(YfoY false)=Some(YdcO true) /\
record_store_prefix 6(strlit "te")200 YCy YamL=Some YbBx /\
first_before YCy YCy YbBx=Some Yop /\
YCy YfP=false /\YCy YdMH=false /\YCy Yop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:YfoY true=Seq Skip Yeo /\
Yeo=DecCall(strlit "te")One(strlit "te_new")[]YamL.
Proof. split;reflexivity. Qed.




Local Abbreviation lookup:=(Yh guestFn_get_account).




Example price_array_shapes:
Yr5=Seq Skip YdMI /\
YdMI=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]YdMH /\
YdMH=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]YfoN /\
YCy YdMI=false /\YCy Yeo=false /\
Qc2.launch_tail=YdcO false.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
End QaMX.

Module QaPY.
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
Import Qax Qbi Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 Qbz Qae QbL Qav.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qbk Q4S Qlb Qct QcI Qdg Qd8.
Import QsU Qvc QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qx7 Qxk Qbrk Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qad.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Import QbJR.

Import QaQw Qa8q Q8d.
Import Qbs Qac QaWX.
Import QbXY.

Import Qc2 Qbzr QaZ QbH.
Import QbOF QBy QOb QaY.
Import Qab QQ Qat Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX Qam.
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Import Base.
Import QfI Qag Qcv QJ QT QN.
Import Qaf.
Import Qfo.
Import Qei Qax.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qao Qch Qcl QaQ Qeh QG Qam.
Import QcR QhL.
Import QhG QaU QfD Qc2.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw QhD QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Import QKr Qev Qd4 QfL Qh6 QfJ Qda Qf4 QaI Qco Qwl QaO QkX Qc9 QZ Qdk QkA.
Import QamH.
Import QaM Qbu QJ Qag.
Import Qfo Qt2 Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ Qn0 Qaa QU Qam Qtm QSN QaM QaZ Qd5 QBb QqT Qanm Qih Qan QaN Qai Qaw QaHR QaKf Qan4 Qg1 QQ QN QT Qau QY Q38 Qaj Qab Qad QZ QOu Qoa.
Import Qctw QbOF QbXY QciG QbOG QbJR Qbps Qbne Qbs QBy Qci Qbzz QaQx.
Import QEz QZX QQM QOe Qkg.
Import QaMX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YgZo {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top /\
forall q n,Yj s tx 208=panSem.Word q ->Yj s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(Ygh q(n2w j)24)+8<=w2n top.

Example environment_tx_slot:spine_slot YCy(strlit "tx")Yeo=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YcPx {F}(start e u:state 64 F)a hp:
mapped start ->reached QG.entry_call start Yeo e ->
caller_path YCy Yop u Yeo e ->
Yo e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_ & _ & Rs & Fn3 & _ & _ & N3).
destruct price_array_shapes as(_ & _ & _ & _ & N5 & _).
destruct after_edit_shape as(_ & E10).
pose proof(YN _ _(proj1 M)_ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(YQm _ _ _ _ _ _ _ _ _ N5 P9)as(pc9 & ls9 & rt9 & v9 & z9 & Ent9 & Run9 & Edge9 & P10).
pose proof Ent9 as(vs9 & _ & L9 & _).
assert(Fn9:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yai e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr & Pp & -> & Older).
change(Yo e ptr)in Pp;unfold Yo in Pp,H9;rewrite H9 in Pp;injection Pp as <-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in * end.
assert(Te:Ya b10(strlit "te")hp)by(unfold b10,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfW _ _ _ _ _ P10)as(t11 & Ev11 & MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(Ykz9 _ _ _ _ _ _ Rs b10 t11 hp a(path_mapped _ _ _ _ M R10)Te Lt Fit Ev11)
as(mid & Visit & Tail & _ & _ & Words).
destruct environment_count_cut as(_ & _ & Check12).
destruct(YgsE _ _ _ _ Fn3 mid t11 Tail)as(u12 & last & Path12 & Rem & Mem & _).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:YaKn YbBx mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgsN _ _ _ mid a _ _ _ _ C11(Yb9s _ _ mid a C11 No12 8)Path12(reached_root _ _)Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark YCy Yop=Skip)by(destruct Yop;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as <-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.

Theorem YiCw {F}(start e u:state 64 F)tx top P:
mapped start ->reached QG.entry_call start Yeo e ->
caller_path YCy Yop u Yeo e ->
Ya e(strlit "tx")tx ->YgfH e tx P ->YgZo e tx top ->
(exists hp,Yo e hp /\w2n top<=w2n hp /\w2n hp<=w2n Yy) ->
Ya u(strlit "tx")tx /\YgfH u tx P.
Proof.
intros M R Pa Tx K(Top & Band)(hp & H & Th & Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(YcPx start e u a hp M R Pa H ltac:(lia)Hl). }
split;[unfold Ya in *;rewrite(YBr _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->Yj u tx d=Yj e tx d).
{ intros d Dd;unfold Yj;apply Kept;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk & Mk & Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn(w2n(n2w j:word 64))Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End QaPY.

Module QaeQ.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaa Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbzr QsU Qvc Qt2 QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qaf Qx7 Qxk Qbrk QbH Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL QZ.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qfo Qad Qbu Qdb.
Import QbXH QpY QcT QaJd.
Import QeH QaD QbtJ QaQw Q8d Qay2 QbhS QG4 QrK Qge QaK7 QaWX Qac.





Theorem YUW {F}(start c:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YfP c ->
lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->
exists key log,w2n key+64<=w2n log /\w2n log+YH<=w2n bo /\
forall p u,reached YfP c p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(YTw _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b & init & Bo & At & Heap & Path).
rewrite Name in Bo;injection Bo as <-.
destruct(YeCH start init bo M B At Heap)as(key & log & L & H & Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _(Yn _ _ _ _ _ _ Path U)).
Qed.
End QaeQ.

Module QbGF.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF QbR Qde QJa Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
 
Import QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Import QPr QbJj Qsf QmI.
Import SourceSemantics.
Definition YaMe(p:prog 64):=match p with panLang.Call _ f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:
forallb(cut_entry Yid YaMe Yvo)(functions guestAst)=true /\
Ye0 Yid YaMe Yvo QG.entry_call=true /\
Ye0 Yid YaMe Yvo YvQ=false /\
forallb(YaE YaMe Qct.writer_family)(functions guestAst)=true /\
excludes_site YaMe Qct.writer_family YtI=true /\
forallb(YaE YaMe YMV)(functions guestAst)=true /\excludes_site YaMe YMV YpV=true /\
YaMe Yaq=false /\YaMe(Seq YpV YrY)=false /\YaMe YvQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf7j input ctxt s0 k s t lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YvQ s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(YvQ,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(YTw YaMe YvQ start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path);rewrite Bo in G;injection G as <-.
destruct(YdAV input ctxt s0 k initial bo D M Located Alloc)as(bs & Older & Keep).
destruct(YaTy YaMe YvQ start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcW s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(Yl t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(YbTP en z bs(n2w 1) (bo+n2w off)%w v(Keep _ _ Path)eq_refl
ltac:(rewrite Yq by(pose proof(w2n_lt h);lia);lia)Exec))end.
Qed.
End QbGF.

Module QaUB.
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
Import Qax Qbi Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 Qbz Qae QbL Qav.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qbk Q4S Qlb Qct QcI Qdg Qd8.
Import QsU Qvc QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qx7 Qxk Qbrk Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qad.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Import QbJR.

Import QaQw Qa8q Q8d.
Import Qbs Qac QaWX.
Import QbXY.

Import Qc2 Qbzr QaZ QbH.
Import QbOF QBy QOb QaY.
Import Qab QQ Qat Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX Qam.
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Import Base.
Import QfI Qag Qcv QJ QT QN.
Import Qaf.
Import Qfo.
Import Qei Qax.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qao Qch Qcl QaQ Qeh QG Qam.
Import QcR QhL.
Import QhG QaU QfD Qc2.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw QhD QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Import QKr Qev Qd4 QfL Qh6 QfJ Qda Qf4 QaI Qco Qwl QaO QkX Qc9 QZ Qdk QkA.
Import QamH.
Import QaM Qbu QJ Qag.
Import Qfo Qt2 Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qam Qtm QSN QBb QqT QaN Qai QaHR QaKf Qan4 Qg1 QQ QN QT QY Q38 Qab Qad QZ Qoa.
Import Qctw QbOF QbXY QciG QbOG QbJR Qbps Qbne Qbs QBy Qci Qbzz QaQx.
Import QEz.
Import QaMX QaPY Qanm Q7w Q3U QfC QpR Qs1 QiM Qaj Qau Qih Qan Qcu QbO.

Import QOu Qn0 Qc1 Qqz QcL QaeQ Qbzr Qdb Qd5 QaZ QJ QgF Qct Qah QQM QOe Qkg QaM QZX Q8d Qaw Qiq Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.










Definition allocation_route:=spine_route YCy Yar.



 
End QaUB.

Module QaIO.
Import Qac.
Import Qbu.
Import QaM.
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
Import Parameters SourceSemantics.
Import QbH Qxb QbGF Qa5o Qd5 Qah Qo4 Qqh Qb0 QaZ QG QQ QN QT QJ QaN Qai Qab QgF Qaa Qag Qa8.
Import alignment.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF Qde QJa Qaa Qah.
Import Qsf QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF Qde QJa Qaa Qah.
Import QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Import QPr QbJj Qsf QmI.
Import SourceSemantics.
Import Qa5o QbGF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yfvy {F}(start s t:state 64 F)lower bo x:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YbbL s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->
evaluate(YbbL,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(YaTy YaFM YbbL start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:Y7 s).
{ eapply(YkX YaFM start s YbbL lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcW s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(Yl t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbHh en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.

Theorem Yf7k input ctxt s0 k s t lower x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YvQ s ->lower<=clock s ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
evaluate(YvQ,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(YTw YaMe YvQ start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path).
destruct(YdAV input ctxt s0 k initial b D M Located Alloc)as(bs & Older & Keep).
pose proof(Small bs(Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcW s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(Yl t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(YbTP en z bs(n2w 1)x v(Keep _ _ Path)eq_refl Bx Exec))end.
Qed.

 
Theorem Ydce input ctxt s0 k initial lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Seq YeU Ygg)initial ->lower<=clock initial ->
exists b,reached QG.entry_call start YkD b /\
follows_route YbRr YkD b(Seq YeU Ygg)initial /\
forall x bo,(forall p u v,Yds5 p=true ->reached YkD b p u ->reached QG.entry_call start p u ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) ->
(forall s bs,reached YkD b YvQ s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(YNz start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YxG _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yjzl _ b initial _ _ _(fun s=>memory s x=memory b x)Same _ Way(proj2 system_effects_checked)C(reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnH YkD=true)R));exact Bo).
pose proof(Yn _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Ydnf p Mark)as[->|[->|Early]].
- eapply Yfvy;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(Yf7k input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H)Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End QaIO.

Module QaUC.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QZX QZW QZ QbNV QaC Qbps Qkg QtI QbL Qbd.
Example address_allocation_after_record:
forallb(cut_entry Yid(Yfy "al_addrs")Yvo)(functions guestAst)=true /\
Ye0 Yid(Yfy "al_addrs")Yvo QG.entry_call=true /\
Ye0 Yid(Yfy "al_addrs")Yvo Yop=false /\
forallb(YaE(Yfy "al_addrs")Qct.writer_family)(functions guestAst)=true /\
excludes_site(Yfy "al_addrs")Qct.writer_family YtI=true /\
forallb(YaE(Yfy "al_addrs")YMV)(functions guestAst)=true /\excludes_site(Yfy "al_addrs")YMV YpV=true /\
(Yfy "al_addrs")Yaq=false /\(Yfy "al_addrs")(Seq YpV YrY)=false /\(Yfy "al_addrs")Yop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaUC.

Module QaRW.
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
Import Qax Qbi Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 Qbz Qae QbL Qav.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qag Qbt QaN.
Import Qsf QDT Qai ProtectedGlobal.
Import QCG Qby Qcs Qdl Qbk Q4S Qlb Qct QcI Qdg Qd8.
Import QsU Qvc QdF QcG Qaxq.
Import QBK QhG Qss Qaq7 QaU Qch Qbc Qx7 Qxk Qbrk Qayo.
Import QCv QBp Qw3 Qff Qee QaL QalC QauX QAm.
Import QvL QBt QCb QaxO Qawk QfO Qtg Qaw QbK Qs1 Qww QBn QcL.
Import QbGv QbSU QtD QfT Qh3 Qa8 Qad.
Import QbXH QpY QcT QaJd.
Import Qb9V QqT.
Import QbJR.

Import QaQw Qa8q Q8d.
Import Qbs Qac QaWX.
Import QbXY.

Import Qc2 Qbzr QaZ QbH.
Import QbOF QBy QOb QaY.
Import Qab QQ Qat Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX Qam.
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Import Base.
Import QfI Qag Qcv QJ QT QN.
Import Qaf.
Import Qfo.
Import Qei Qax.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qao Qch Qcl QaQ Qeh QG Qam.
Import QcR QhL.
Import QhG QaU QfD Qc2.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw QhD QpF Qak Qbc QQ QpQ Qbt QbD.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Import QKr Qev Qd4 QfL Qh6 QfJ Qda Qf4 QaI Qco Qwl QaO QkX Qc9 QZ Qdk QkA.
Import QamH.
Import QaM Qbu QJ Qag.
Import Qfo Qt2 Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qam Qtm QSN QBb QqT QaN Qai QaHR QaKf Qan4 Qg1 QQ QN QT QY Q38 Qab Qad QZ Qoa.
Import Qctw QbOF QbXY QciG QbOG QbJR Qbps Qbne Qbs QBy Qci Qbzz QaQx.
Import QEz.
Import QaMX QaPY Qanm Q7w Q3U QfC QpR Qs1 QiM Qaj Qau Qih Qan Qcu QbO.

Import QOu Qn0 Qc1 Qqz QcL QaeQ Qbzr Qdb Qd5 QaZ QJ QgF Qct Qah QQM QOe Qkg QaM QZX Q8d Qaw Qiq Qf9.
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
Import Qac.
Import Qbu.
Import QaM.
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
Import Parameters SourceSemantics.
Import QbH Qxb QbGF Qa5o Qd5 Qah Qo4 Qqh Qb0 QaZ QG QQ QN QT QJ QaN Qai Qab QgF Qaa Qag Qa8.
Import alignment.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF Qde QJa Qaa Qah.
Import Qsf QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF Qde QJa Qaa Qah.
Import QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Import QPr QbJj Qsf QmI.
Import SourceSemantics.
Import Qa5o QbGF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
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
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad Ql7 Qb0 Qab QA4 QaJ QU Qak QY Qc2.

Import Qbc7 Qas7 QO4 QhD Qav Qbz Qa2 QaF QaZ Qaw QbR QJF.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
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
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam QlL.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Import QJF.
Import Qqh Qaw1 QOd QagF QaL QaS Qc7 Qd5 Qbu Qah QgF Qbd QaY QZ Qdb.
Import Qbc7 QbH.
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
Import extra.
Import Qao Qch Qax Qb0 QbyQ QcR Qc2.
Import QaB QJF QaZ Ql7.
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
Import lemmas.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qba QbJ QaU.
Import words.
Import QcG Qd8 Qct.
Import Qbt QbR Qbk QaU.
Import QgF QcL Qai QjZ Qjm Qas7 Qaw Qae QQ Qdg QcI Qa8 Qax Qao QaW Qab Qbz QaN Qbi Qiq Qf9 QwR QfB Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Import QQh Ql7 QA4 QcN QaF QY Qak QaP Qah Qbd.
Import QFT QagF QaS Qaa QaB Qc7 QZ QaJ.
Import Qaw1 Qdy Qag Qav QaC Qkr.
Import Qa6H QaOx QaGT QaL Qqh QcL.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae Qav Qab.
Import Qa0 Qdq QiM Qdj QbR Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qbk Q4S Qam Qlb Qct QcI Qdg Qd8.
Import Qbu Qdb.
Import QZX QZW QZ QbNV QaC Qbps Qkg QtI QbL Qbd.
Import QaUB QGI QaIO Qafj QaUC QOu Qxb QaOx Qqz Qah QgF Qih QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 



 
Definition Yltu {F}(start:state 64 F)lower:=forall p u v be,Yds5 p=true ->
reached QG.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End QaRW.

Module QdtS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcw Qax Qd9 QdC Qdq QiM.
Import Qgq Qgs Qg9 QboZ Qb8T Qb2f QcgQ QbCq Qb8V Qbv6 Qa2T QbWU Qctv QcGR Qey Qb3t QciF Qbi Qfl QaP Qao QfH Qaa QabG Qaj Qau Qan Qb8U QeY.
Import Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import QaB Qas7 QhD QO4 QcE Qc7 Qci Qbu Qd5 QaJ QaY.
Import Qai.
Import QaLR QaRW QabV Qih.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Definition heads:=match YbGg with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:YbGg=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq Yfkv Ydjw)))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma environment_route:Ya32 Ya0T Yo0 Yzu.
Proof. unfold Ya0T;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]]. Qed.

 
Theorem YiCB {F}(s t:state 64 F)hp fp sp:mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(before_mark(Ylj "execute_block")Yo0,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\Yo t(Yaa hp(n2w 120)) /\w2n hp+120<=w2n(Yaa hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq YafQ(Seq Yeh9 YbGg)),s)=(None,t))in Run.
destruct(Ya3 _ _ _ _ Run)as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(Ya3 _ _ _ _ R)as(b & Alloc & Rest).
destruct(Ya3 _ _ _ _ Rest)as(c & Clear & Writes).
destruct(Yeq6 s b hp fp sp M P O Alloc)as(B & Pb & _ & Fit & _).
assert(Mb:=YP _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yaa hp(n2w 120)));lia).
pose proof(YP _ _ _ _ Clear Mb)as Mc.
destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(Y2T b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G & _).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(YbGi _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & _).
destruct(YbGi _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2 & W2 & M2 & L2 & G2 & _).
destruct(YbGi _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3 & W3 & M3 & L3 & G3 & _).
destruct(YbGi _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4 & W4 & M4 & L4 & G4 & _).
destruct(Ya3 _ _ _ _ W4)as(u & Put & Tail).
pose proof(proj2(Ybi _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(YfuR F u t hp(YP _ _ _ _ Put M4)Bu Room Tail)as(Gt & _).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold Yo;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.

 
End QdtS.

Module QKS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcw Qax Qd9 QdC Qdq QiM.
Import Qgq Qgs Qg9 QboZ Qb8T Qb2f QcgQ QbCq Qb8V Qbv6 Qa2T QbWU Qctv QcGR Qey Qb3t QciF Qbi Qfl QaP Qao QfH Qaa QabG Qaj Qau Qan Qb8U QeY.
Import Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu.
Import QZZ QL1 QYt Qb0 Qbl Ql7 QbB Qd3 QaN Qa5 QA4 Qdz Qmb.
Import Qo4 Qdb Qbz.
Import QaF4 QJF QcB QaL QaS QZ Quu Qae QaZ.
Import QbR QdB QcJ.
Import QaB Qas7 QhD QO4 QcE Qc7 Qci Qbu Qd5 QaJ QaY.
Import Qai.
Import QaLR QaRW QabV Qih.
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
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Import QPq Qcs QiO QhV.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR QT Qah QaU Qba QaD Qbk QQ Qaf QJ Qfj QaS QbG QbWK QbB Qaa QN QG Qym Qby QcG Qc0 Qad Qam Qav Qae.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import Qab QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import QdtS QhV Qb4 QeH Qef QaD QaVV Qci Qag Qd5 Qah Qdq Qby Qcs QiO Qba Qlb Qct Qdj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Ygbf input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\Yo st stop /\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(YkY _ _ _ _ Returned).
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(Yfan _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run)as(base & stop & B & _ & H & _ & Lo & _).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.

Example header_observer_checked:
List.forallb(YaE Yav0 YFF)(functions guestAst)=true /\
List.forallb(YaE Yav0 Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YcIG {F} a b(s u:state 64 F):code s=Yi ->
Yav0(Seq a b)=false ->excludes_site Yav0 YFF a=true ->
reached(Seq a b)s Yyk u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yyk u.
Proof.
intros C Off Clean Path;assert(Mark:Yav0 Yyk=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 header_observer_checked)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.

 
Theorem Yi2j {F}(start u:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Yyk u ->Yo u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached Yyk u p st ->
FLOOKUP(globals st)YaD=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry Yyk u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIG Yf2 _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIG Ymg _ a u(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIG YmB _ b u(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIG mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIG YBP _ d u(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals e)).
{ destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcpE(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
assert(Within:keeps_key YaD YsQ Yyk=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:YjF(Ykk(w2n buf+64))u).
{ refine(Ym0 YDO e(w2n buf+64)Ce _ Yav0(proj2 header_observer_checked)Marks Writes Floor Yyk u T5 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yam _ _ Closed _ _ _ _(YN _ _(proj1 M)_ _ Path)Within Visit)).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.

Example location_keys_checked:
forallb(Qah.entry_ok sk_key Ydm)(functions guestAst)=true /\
forallb(Qah.entry_ok(strlit "journal")Ydm)(functions guestAst)=true /\
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\
forallb(Qah.entry_ok YaD YsQ)(functions guestAst)=true /\
forallb(Qah.entry_ok Yg3 YJm)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma environment_route:Ya32 Ya0T Yo0 Yzu.
Proof. unfold Ya0T;repeat first[apply Ycmt|apply Ycms;[reflexivity|vm_compute;reflexivity|]]. Qed.

 
Definition YdtT {F}(before:state 64 F)(a:word 64):=
w2n YF<=w2n a /\
(forall ws,FLOOKUP(globals before)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall buf,FLOOKUP(globals before)YaD=Some(ValWord buf) ->w2n buf+64<=w2n a) /\
(forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\
(forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n a) /\
(forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).

Theorem Y3i input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall before,reached QG.entry_call start YoP before ->lower<=clock before ->
exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\Yo before hp /\w2n(be+n2w 32)%w+8<=w2n hp /\
Yho start(be+n2w 32)%w /\YdtT before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yc3R start before(proj1 M)A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(YaJe start en(proj1 M)En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(Ybf4 input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(YdyL input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(Yf6d input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(YaH _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(YdOQ start st(proj1 M)Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YaJe start en3(proj1 M)En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(YddQ start h3 h2(proj1 M)To3 To2)as ->.
destruct(YpR h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YexI input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaG(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YerK start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(Ya7M start v YnQ M Base(YGk _ _ D)eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(Ydur input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor
(ex_intro _ ws(conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(YerM start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(YaG2 start env lower M Base Prior Saved E ltac:(pose proof(YaH _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t & Path & Tail).
pose proof(Yd3 _ _ _ _ _ Path)as At.
pose proof(YcPN t before(YN _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last & Run & Mg).
destruct(YiCB env last hp fp sp Me P O Run)as(Be & Ht & Grow).
unfold Yo in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply Yq;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
 
pose proof(YN _ _(proj1 M)_ _ To2)as C2.
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked) (proj1 M)To2)as(sti & Reach & Route).
pose proof(YN _ _(proj1 M)_ _ Reach)as Cst.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ sti h2(proj1 header_scan_checked) (proj1(proj2 header_scan_checked))Cst Route))as(mid & RunB & MgB).
pose proof(Yf6 _(@YgZ _)_(proj2(proj2 header_scan_checked))_ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(Yx h2)=snd(Yx sti));rewrite <-MgB,MgS;reflexivity).
destruct(YBd start sti M Base Reach)as(buf & log & stop & (Sk & J & _ & Ps) & Gbl & Glog & _).
destruct(Ygbf input ctxt s0 k sti D Reach)as(bs & stop' & Bs & Ps' & Gbs).
unfold Yo in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as <-;injection Ps' as <-.
destruct(Yi2j start h2 hdr M Base To2 ltac:(unfold Yo;rewrite Gh;exact Ptr))as(nib & Gnib & Nk).
pose proof(Nk _ _(reached_root _ _))as N2.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
 
assert(Carry:forall key allowed val,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed YfU=true ->keeps_key key allowed QfH.constructor_tail=true ->
FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(Yam _ _ Cl _ _ _ _(YN _ _(proj1 M)_ _ Resume)K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(Yao _ _ Cl(YfU,_) (YN _ _(proj1 M)_ _ En)K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)YaD=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ CWs _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yg3 YJm YnQ=true)Next));exact Wv. }
 
clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(Yaa hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold YdtT;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as <-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as <-;lia]]]]].
Qed.
End QKS.

Module Qax3.
Import QaN Qab Qafj QKS Qb7.
Import Qaj Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC Qas Qai QbR Qft QaQ QU Qaa Qac QN QT Qaf QJ QQ QG.
Import Qah Qaz Qb4 Qba Qby Qb2 QaB QUZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yap5 args sys input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->
YbO b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
Yyx args b sys ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
w2n(YE bs)+64<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(Y2N start b lower M(Yad _ _ _ D)U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tbb.
destruct(Y3i input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _ & Loc).
rewrite BeB,Be in Name;injection Name as <-.
intros(vs & fn & ls & rt & _ & _ & Es)Root.
destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
destruct location_keys_checked as(CSk & _).
rewrite(proj2(Yam _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm YoP=true)ToB))in Sk.
exact(proj1(proj2(proj2(proj2 Loc)))_ Sk).
Qed.
End Qax3.

Module QbS8.
Import Qaz.
Import QlT.
Import Qaq.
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
Import QaGY QCE Qa9C QY QT Qah QR6 QQH QFB QaDp QaBA Qy3 QEK QuV Qp7 QaK QZ Qap Qawa QuH QaD QacC QQ Qbp Qab Qai QcO Qcf Qaf Qc1 QJ Qag Qaa Q6C QN QG QaO Qeu QaE1.
Import QaVh Qbww.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Definition YffR(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder fence first:Prop:=
exists kb,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord kb) /\
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log /\
(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).

Theorem Yd21 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
(forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab) ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\YffR start s t bs pl rows n bo arr tx log builder fence first /\(forall a,YA tx 72 a \/YA fence(w2n first-w2n fence)a ->memory t a=memory s a) /\Ya0 t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y /\forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords(Pair & Old);split.
- refine(Yap7 s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
+ exact(YbCK x y bs pl rows n bo arr tx log builder msg fence first Eq).
+ exact(YbUl x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(Rt & (Pt & Same) & StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj(proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(YbaE bs pl rows n bo arr tx log builder fence first kb a ltac:(lia)Before KeyGap After TF W). }
refine(Y6d Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yddu start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
split;[exact(Yap7 s h y bs pl rows n bo arr tx log builder msg fence first(YbCK s h bs pl rows n bo arr tx log builder msg fence first Eq)Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s).
Qed.

Theorem YhkB input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->Yce s ->YbT s tx ->Ybx s msg ->
YjE s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
eval s Yan=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\YffR start s t bs pl rows n bo arr tx log builder fence first /\Yce t /\YbT t tx /\Ybx t msg.
Proof.
intros D start main M Base Sys Path Time U P After(ev & rec & Fr & Lim & Gap & Stack)Fields Warm
(prior & (rn & L & Facts) & Bound)Fetch Run.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot.
pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(Yd21 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L
D M Base Sys Path Time U P After Fr Gap Lim Stack Floor
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch Run)
as((next & (c & Post) & End) & Pair & Saved & Same & Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_ & _ & _ & _ & (hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _) & _).
pose proof(w2n_lt hp).
split.
- apply(Yhg s t tx Fields);intros spec In;apply Same;left.
pose proof(YLM spec In);unfold YA;rewrite Yq by lia;lia.
- refine(YqU s t msg ltac:(lia)_ Warm).
intros a In;apply Same;right;unfold YA in *;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End QbS8.

Module QcGU.
Import Ast.
Import SourceSemantics.
Import Qa5r QaMV QG QJ QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Q9R QbS8 Qa9C QCm QaDs QfG QaD Qaz QZ.
Open Scope N_scope.

Theorem YhkC input ctxt s0 k p(sys:state 64 HostMemory.HostMemory)head s t bs pl rows n bo arr tx log builder fence first cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p head ->
YKG start pl ->
Y6h sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
(forall a,YaGP head bs pl bo a ->memory s a=memory head a) ->
YffR start s t bs pl rows n bo arr tx log builder fence first ->
forall a,YaGP head bs pl bo a ->memory t a=memory head a.
Proof.
intros D start Sys At Low((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab & _ & _ & J & _ & _ & _ & End & BA & _) & _)
Journal Earlier(kb & Init & Bs & Key & Saved).
rewrite Journal in J;injection J as <-.
specialize(Low kb Init).
pose proof(w2n_lt arr).
intros a E;rewrite <-(Earlier a E);apply Saved.
destruct(Ybeb head bs pl rows n log bo arr builder tx a ltac:(lia)ltac:(lia)E)as(b & len & R & W).
assert(Away:w2n kb+32<=w2n a /\(w2n a+8<=w2n bs \/w2n bo<=w2n a)).
{ destruct E as[E|(_ & Below & _ & Work & _)].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- pose proof(proj2(proj1(YcDh input ctxt s0 k sys p head a D Sys At)Work)kb Init);lia. }
split;[right;lia|split;[lia|split;[lia|]]].
exists b,len;split;[left;left;exact R|exact W].
Qed.
End QcGU.

Module QbaZ.
Import panLang.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QbGC Qh8 QU QyC Qcz QiR Qoc Qdu Qdi Qa1 Qbj Qa5 QQ Qcy Qab QaC QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition YcLg {F}(x y:state 64 F):Prop:=
exists mid fin ep en z,
reached YU x Ybv mid /\Yl mid=Yl x /\
Ya mid(strlit "done")(n2w 1) /\evaluate(Ybv,mid)=(None,fin) /\
~Ya fin(strlit "go")(n2w 0) /\y=YcP x fin(strlit "done") /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep Yky=Some(ValWord(n2w 0)) /\
reached Ybv mid YfB ep /\evaluate(YfB,ep)=(None,fin) /\
Yl en=Yl ep /\reached YfB ep Qcz.finish_body en /\
((exists rv,evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) /\Yl fin=Yl z) \/
(exists exn,evaluate(Qcz.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl fin=Yl u)).

Theorem continuing_cleanup {F}(x y:state 64 F)j:
mapped x ->evaluate(YU,x)=(None,y) ->Yal Yap y=true ->
YbM x y j ->
YcLg x y.
Proof.
intros M Run Next(mid & fin & work & Sel & Done & Same & End & _).
assert(At:reached YU x Ybv mid).
{ change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv)).
eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Sel)]. }
assert(Eq:y=YcP x fin(strlit "done")).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv),x)=(None,y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Ygf,?st)]=>change(evaluate(Ygf,st)=(None,mid))in Sel end.
rewrite Sel,End in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;now injection Run. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Eq in Next;destruct(YeF _ Next)as(w & Guard & Pos & _).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity. }
destruct(YafT mid fin Done End)as(ep & _ & Epi & [(Stop & _)|(Test & Arm & Eval)]);[contradiction|].
destruct(YcIo ep fin(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Arm)Eval)as(en & z & Frame & Visit & Exit).
exists mid,fin,ep,en,z;do 12(split;[assumption|]);exact Exit.
Qed.
End QbaZ.

Module QaEI.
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
Import QY QT Qah QU QRN QeO Qel Qce QaK QZ QbF Qap QaE QaV QQ Qbp QaH Qcf QJ Qac QiU QN QEZ Qatl Qay QhH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.


 
Lemma YbQb {F} (op:N) (Kind:List.In op Yapf)main(start a out:state 64 F)ev rec watch:
Ya0 a ev rec ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
Yen ev rec watch ->
let Q:=fun y:state 64 F=>memory y watch=memory a watch /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y in
(forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->
memory y watch=memory a watch) ->
evaluate(Yz,a)=(None,out) ->YD out ev /\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold YD;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.

Definition Y3a(ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.

Lemma YitV {F} main(start s t:state 64 F)ev rec:
Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh guestFn_op_selfdestruct)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_selfdestruct,h)=(r,y) ->Yaf r ->
forall x,Y3a ev x ->memory y x=memory s x) ->
evaluate(Yz,s)=(None,t) ->
YD t ev /\Yj t ev 112=Yj s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,Y3a ev x ->YD t ev /\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold Y3a in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(YbQb 255(or_intror(or_introl eq_refl))main start s t ev rec x St Site Fetch M Fr Gap Hd
(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where)Run).
Qed.
End QaEI.

Module Qa4l.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qaf6 QbS7 Qctu QY QaE Qnl QbE Qcy Qbj Qa1 QaQ Qa5.
Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yu1(s:S)msg bs:Prop:=
forall ev,YD s ev ->Yxz s ev msg bs.

Lemma YjwI(head:S)msg bs dst:
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
Yu1 head msg bs.
Proof.
intros Slot To End.
intros ev A;refine(YgYJ head head ev msg bs dst To End _ A).
intros[(child & Act & Bad)|Bad];[exact(Bad(Slot child Act))|exact(Bad eq_refl)].
Qed.

 
Definition Yhhe(head:S)msg bs(Filter:S->S->Prop)cut(C G:S->Prop):Prop:=
exists x y ev,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
Yu1(dec_clock x)msg bs /\YD y ev /\~Yxz y ev msg bs /\
Filter(dec_clock x)y /\
(~YD x ev \/Yj y ev 112<>Yj x ev 112 \/
exists pm,Yj x ev 112=panSem.Word pm /\Yj y pm 32<>Yj x pm 32).
End Qa4l.

Module QcZI.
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

Import QGw QaEI Qbrp Qa4l QbM QY Qh8 Qah QeO Qel QfF QZ QbF QaE QQ QcO Qcf Qac Qag Qni QN QdO QhH Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhXk(s t:S)tx msg hp bs:
Yo t hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
mapped s ->Yce t ->evaluate(Ywz,s)=(None,t) ->
Yfe s t tx msg /\ (Yu1 s msg bs ->Yu1 t msg bs).
Proof.
intros Hp Cap Msg Tx Ms Stack Run.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(H:Yo s hp).
{ unfold Yo in Hp;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Keys in Hp;[exact Hp|unfold Yie,Ylu;cbn;tauto]. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Keep:Yfe s(set_locals(locals s)u)tx msg).
{ refine(YaYT s _ tx msg hp hp H Hp(N.le_refl _)D Byte _).
intros p Cell;apply Words;pose proof(Ybxf s tx msg hp H Msg Tx p Cell);lia. }
split;[exact Keep|].
intros Loc e Active;unfold YD in Active;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord e))in Active.
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in Active;injection Active as <-.
destruct(Loc ev A)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr.
destruct(Ynl en u ev rec err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
assert(W:forall x,Y3a ev x ->memory u x=memory s x).
{ intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold Y3a in Where;destruct Where as[->|Above];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro Eq;apply(f_equal w2n)in Eq;lia]).
exact(High x Hd). }
split;[unfold Yj;cbn[set_locals memory];rewrite W by(now left);exact Slot|].
split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Keep);exact Field|].
unfold Yj;cbn[set_locals memory];rewrite W by(now right);exact Field.
Qed.

Lemma YdQs(z t:S)tx msg bs:
mapped z ->Yce t ->
(exists hp,Yo t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
Yfe z t tx msg /\ (Yu1 z msg bs ->Yu1 t msg bs).
Proof.
intros M Stack(hp & Hp & Cap & Msg & Tx)Cases.
assert(F:forall a b:S,Yl b=Yl a ->Yu1 a msg bs ->Yu1 b msg bs).
{ intros a b Eq;change(Yu1(Yl a)msg bs ->Yu1(Yl b)msg bs);now rewrite Eq. }
destruct Cases as[Eq|(h & u & H & Catch & U)].
- exact(conj(Ygl z t tx msg Eq)(F z t Eq)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Hu:Yo u hp)by(unfold Yo in *;now rewrite <-(f_equal globals U:globals t=globals u)).
assert(St:Yce u).
{ destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YhF t u ev rec);[|exact St].
change(Yx(Yl u)=Yx(Yl t));now rewrite U. }
destruct(YhXk h u tx msg hp bs Hu Cap Msg Tx Mh St Catch)as(K & L).
split.
+ exact(Ygn z h t tx msg(Ygl z h tx msg H)
(Ygn h u t tx msg K(Ygl u t tx msg U))).
+ intro Loc;exact(F u t U(L(F z h H Loc))).
Qed.
End QcZI.

Module QaIt.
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
Import Qbrp QGm QZ Qap Qf7 QxN QbW QeX QaR Qaq QaO Qad Qbm QaT.
Open Scope N_scope.

Definition YcO6 {F}(s:state 64 F)ev tx msg:=
Yiy s ev(fun p=>record_word s tx msg p \/p=(ev+n2w 88)%w).

Lemma YgTP {F}(s:state 64 F)bs tx msg fence first owns data size:
YZ s bs tx msg fence first owns ->owns data size ->w2n msg+176<=w2n data ->
forall p,record_word s tx msg p ->w2n p+8<=w2n data \/w2n data+size<=w2n p.
Proof.
intros R O Above p Word.
destruct(YaZf s bs tx msg fence first owns data size R O Above)
as(hp & old & fresh & warm & Ptr & _ & Tx & _ & Ready & Apart).
destruct R as(h & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _).
apply Apart.
destruct Word as[->|(spec & Kind & [->|(top & r & base & len & _ & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s top hp r q(proj1 Tr) (Ready q I)Same)as Id;subst q.
right;right;right;exists r,base,len;auto.
Qed.

Lemma YbOk {F}(s:state 64 F)ev rec bs tx msg fence first hp:
YG ev ->Ycp s ev rec ->Yjs s bs tx msg fence first ev ->
Yo s hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
YcO6 s ev tx msg.
Proof.
intros(Pf & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & _) & _)Res H Hi Msg Tx.
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p[Watch| ->].
- pose proof(Ybxf s tx msg hp H Msg Tx p Watch)as Bound.
intros[(i & In & ->)|Span];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above & owns & Rt & O).
destruct(YgTP s bs tx msg fence first owns data _ Rt O Above p Watch);lia.
- assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros[(i & In & E)|Span];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End QaIt.

Module QbeE.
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
Import QaIt Qbrp Quw QY Qqa QfB QbW QaO Qad Qng QeE Qcd.
Open Scope N_scope.

 
Lemma YgPn {F}(s t:state 64 F)tx msg hp:
YfO s tx ->Yo s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
forall p,record_word t tx msg p ->record_word s tx msg p.
Proof.
intros(St & Cr)H Dom Byte Keep p[A|(spec & Kind & [Slot|(h & r & base & len & _ & Field & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- assert(Link:YfH s tx spec)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & q & H0 & Old & Live).
pose proof(Yc7 s hp h0 H H0)as Eq;subst h0.
assert(Same:Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ apply Keep;right;exists spec;auto. }
rewrite Same,Old in Field;injection Field as Addr.
assert(New:YaM t hp q).
{ apply(Yed s t hp q Live Dom Byte).
intros b n a Sg C;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,q,b,n;auto 6. }
pose proof(Ya6 t hp h q r(proj1 New)(proj1 Tr)Addr)as Id;subst r.
right;exists spec;split;[exact Kind|right];exists hp,q,base,len;auto 6.
Qed.

Definition Yadw {F}(s t:state 64 F)ev:Prop:=
Yj t ev 88=Yj s ev 88 /\
forall l,Yj s ev 88=Word l ->forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i.




Import Qf7 QZ Qap.

 
Definition Ycyf {F}(s t:state 64 F)tx msg(hp:word 64):Prop:=
forall p,record_word t tx msg p ->
record_word s tx msg p \/ w2n hp<=w2n p<scratchStart.

Lemma Ydte {F}(s t:state 64 F)ev tx msg hp rec:
YG ev ->Ycp s ev rec ->Yo s hp ->
YcO6 s ev tx msg ->Yadw s t ev ->
Ycyf s t tx msg hp ->YcO6 t ev tx msg.
Proof.
intros(_ & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Safe)Ptr
(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear) (Pub & Header)Back.
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold YfF;rewrite !Header by(first[exact Slot|cbn;auto]);auto.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p[W|R];[|apply Clear;auto].
destruct(Back p W)as[Old|Fresh];[apply Clear;auto|].
change scratchEnd with 2965299200 in Roof.
intros[(i & In & ->)|Span].
+ rewrite Yq in Fresh.
* lia.
* change(dimword 64)with 18446744073709551616;cbn in In;intuition lia.
+ assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(proj2(Safe l data cap Slot Data Size Small)ltac:(lia) (cap-1)ltac:(lia))
as((h & H & Bound) & _).
unfold Yo in Ptr;rewrite Ptr in H;injection H as Eq;subst h;lia.
Qed.
End QbeE.

Module QdtT.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY Qjc QT QU QZ QaI QQ Qgr Qmy Qbf QaG QHK QaxT QN Qaq Qar QaO Qsz Qad Qa4 Qng QaT QeE Qcd Qae.

Open Scope N_scope.

Import QbeE Qbrp Quw Qqa Qoi QbW Qb3d.
Import Parameters.
Local Opaque evaluate Yi.

Lemma Yico {F}(s t u:state 64 F)tx msg hp top:
Ycyf s t tx msg hp ->Ycyf t u tx msg top ->
w2n hp<=w2n top ->Ycyf s u tx msg hp.
Proof.
intros A B Le p W;destruct(B p W)as[Mid|Fresh];[exact(A p Mid)|right;lia].
Qed.

Lemma YlBk {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))
key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfO s tx ->Ycyf s t tx msg hp.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run(St & Cr).
destruct(YdS8 s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as((stop & old & fresh & warm & Stop & _ & Hi & _) & Cells & _).
intros p[A|(peer & Kind & [Addr|(h & q & b & len & H & Field & Tr & Seg & Cell)])].
- left;now left.
- left;right;exists peer;auto.
- assert(Fit:record_offset peer+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Cells in Field by exact Fit.
destruct(classic(peer=spec))as[->|Ne].
+ rewrite Slot in Field;injection Field as Eq.
destruct(Yb7g s t hp r key(Word value)ret Linked Ptr Align Limit Key Map T K V Run)
as[Same|(ns & ord & top & Pt & _ & New)].
* pose proof(Ya6 t hp h r q(proj1 Same)(proj1 Tr)Eq)as Id;subst q.
left;right;exists spec;split;[exact Kind|right];exists hp,r,b,len;auto 6.
* pose proof(Ya6 t top h _ q(proj1 New)(proj1 Tr)Eq)as Id;subst q.
pose proof(Yc7 t stop top Stop Pt)as Id;subst top.
pose proof New as((Base & _ & Str & Rep) & _).
destruct(Ycu t stop _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Hdr & NR & OR) & KL & KN & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
{ left;right;exists spec;split;[exact Kind|right];exists hp,r,(Yv r),88.
refine(conj Ptr(conj Slot(conj Linked(conj(or_introl(conj eq_refl eq_refl))Cell)))). }
all: right;unfold YA in Cell;change(w2n Yy)with scratchStart in Hi;
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR,Cell,End;lia.
+ assert(Link:YfH s tx peer)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & other & Heap & Other & Row).
pose proof(Yc7 s hp h0 Ptr Heap)as Id;subst h0.
rewrite Other in Field;injection Field as Eq.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Ya84 s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Ne)Slot(proj1 Linked)Other(proj1 Row))as Apart.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(New:YaM t hp other).
{ apply(Yed s t hp other Row Domain Byte).
intros c n0 a Sg C.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide c n0 Sg)as(Low & Len & Top).
exact(YjU s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
c n0 a Low Len Top((proj1(YeZ _ _))Apart c n0 Sg)C). }
pose proof(Ya6 t hp h other q(proj1 New)(proj1 Tr)Eq)as Id;subst q.
left;right;exists peer;split;[exact Kind|right];exists hp,other,b,len;auto 6.
Qed.
End QdtT.

Module Qa1U.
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
Import QGw Qbrp QY QaOF Qqa QZ Qac QbW Qbf QaG Qaq Qar QaO Qad Qbm QaT QeE Qcd.
Open Scope N_scope.

Definition Yahi {F}(s t:state 64 F)tx msg:Prop:=
forall p,record_word s tx msg p ->memory t p=memory s p /\record_word t tx msg p.

Lemma YbNw {F}(s u t:state 64 F)tx msg:
Yahi s u tx msg ->Yahi u t tx msg ->Yahi s t tx msg.
Proof.
intros A B p W;destruct(A p W)as(E & V);destruct(B p V)as(Ft & Post);exact(conj(eq_trans Ft E)Post).
Qed.

Lemma Yb8i {F}(s t:state 64 F)tx msg:
Yl t=Yl s ->Yahi s t tx msg.
Proof.
intros E p W;pose proof(f_equal(@memory 64 _)E:memory t=memory s)as Mem.
split;[now rewrite Mem|].
destruct W as[A|(spec & Kind & [Slot|(hp & r & base & len & H & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists hp,r,base,len.
refine(conj _(conj _(conj(Yhs s t hp r Mem(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Tr)(conj Seg Cell)))).
+ change(Yo(Yl t)hp);rewrite E;exact H.
+ unfold Yj;rewrite Mem;exact Slot.
Qed.

Lemma YdQm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
Yj t msg 32=Yj s msg 32 ->
(forall spec,call_mark spec ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,Yo s hp ->
Yj s tx(record_offset spec)=Word(Yv r) ->YaM s hp r ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Yahi s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)Dom Byte Field Slots Keep.
intros p[->|(spec & Kind & [->|(h & r & b & len & H & Slot & Tr & Seg & Cell)])].
- split;[exact Field|now left].
- split;[exact(Slots spec Kind)|right;exists spec;auto].
- split;[exact(Keep spec Kind h r H Slot Tr b len p Seg Cell)|].
right;exists spec;split;[exact Kind|right].
pose proof(Yed s t h r Tr Dom Byte(Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(Ya6 t h top r q(proj1 Post)Ready Same)as Id;subst q.
exists top,r,b,len;rewrite Slots by assumption.
exact(conj Ptr(conj Slot(conj(conj Ready(proj2 Post))(conj Seg Cell)))).
Qed.

Lemma Ybjv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yahi s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _)R Ptr Dom Byte Keep.
pose proof(Yc7 s hp h Ptr H)as Eq;subst h.
refine(YdQm s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Yc7 s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;apply Keep;lia.
Qed.
End Qa1U.

Module Qay7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QbeE QdtT Qa1U Quw QY QT QU Qqa QQ Qgr Qag QaG QHK QN Qar QaO Qsz Qad Qa4 QaT Qcd Qae.
Open Scope N_scope.

Import Parameters.
Local Opaque evaluate Yi.


Import finite_map.

Definition covered_step {F}(s t:state 64 F)tx msg:Prop:=
forall hp,Yo s hp ->exists stop,Yo t stop /\
w2n hp<=w2n stop /\Ycyf s t tx msg hp.

Lemma YFd {F}(s t u:state 64 F)tx msg:
covered_step s t tx msg ->covered_step t u tx msg ->covered_step s u tx msg.
Proof.
intros A B hp H;destruct(A hp H)as(top & Pt & Le & X).
destruct(B top Pt)as(stop & Ps & Le2 & Y).
exists stop;exact(conj Ps(conj(N.le_trans _ _ _ Le Le2)(Yico s t u tx msg hp top X Y Le))).
Qed.

Lemma YLg {F}(s t:state 64 F)tx msg:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->covered_step s t tx msg.
Proof.
intros Data Dom Byte hp H.
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(M:memory t=memory s)by exact(f_equal fst Data).
exists hp;split;[unfold Yo;now rewrite G|split;[lia|]].
intros p W;left.
destruct W as[A|(spec & Kind & [Slot|(h & r & base & len & Ph & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists h,r,base,len.
refine(conj _(conj _(conj(Yhs t s h r(eq_sym M)(eq_sym Dom)(eq_sym Byte)Tr)(conj Seg Cell)))).
+ unfold Yo in Ph;now rewrite G in Ph.
+ unfold Yj in Slot;now rewrite M in Slot.
Qed.

Lemma Y20 {F}(s t:state 64 F)tx msg hp stop:
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->YfO s tx ->
Yahi s t tx msg ->covered_step s t tx msg.
Proof.
intros H P Le Dom Byte L Fr h Ph.
pose proof(Yc7 s hp h H Ph)as Eq;subst h.
exists stop;refine(conj P(conj Le _)).
intros p W;left;exact(YgPn s t tx msg hp L H Dom Byte(fun a U=>proj1(Fr a U))p W).
Qed.

Lemma Yekr {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))
key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfO s tx ->covered_step s t tx msg.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links h Ph.
pose proof(Yc7 s hp h Ptr Ph)as Eq;subst h.
destruct(Yb9U s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run)
as(stop & target & Stop & Span & _).
exists stop;exact(conj Stop(conj(proj1 Span)
(YlBk s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret
Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links))).
Qed.
End Qay7.

Module Qctx.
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
Import QdV QaA Qa1U Qbb QY QT QU QlY QEb QZ QaI QdL QQ Qac QbW Qmy Qayq Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma YdQn {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec<>24 /\record_offset spec<>56) /\
List.In item fresh /\Yaj s tx(record_offset spec)(Yv item)) ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yv item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Yahi s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YjU en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(YdQm s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yv item<>Yv q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(YadE old fresh item q(proj1(YNg _ _ ND))Old Iq).
- intro E;apply(YadE(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
refine(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member _ Sl(proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.

Lemma YgO5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset spec)name,s)=(None,t) ->
Yahi s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(YdQn s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj _(conj _ Slot)));[lia|]. rewrite Eq;apply in_elt.
Qed.

Lemma YgO4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yahi s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(YdQn s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qctx.

Module Qbrq.
Import Base.
Import words.
Import panSem.
Import QaA QY Qjc QZ QaI QbW Qbf QaG QQ3 Qaq Qar QaO Qad Qng QaT QeE Qcd.

Import Qa1U Qctx QGw Qbrp Qqa QQ QU QT Qbm Qac QN.
Import extra.
Import string.
Import mlstring.
Import Ast.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma Ybxd {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp base bytes:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->YR bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->Yahi s t tx msg.
Proof.
intros Tables Post Ptr Owned Before Domain Byte Keep.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & TxFence & Fence & Msg & First & _).
pose proof(Yc7 s hp cap Ptr Heap)as Eq;subst cap.
refine(YdQm s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind cap row H Slot Linked b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Yc7 s hp cap Ptr H)as Eq;subst cap.
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
spec(Yv row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(Ya6 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Low Wide b len Seg)as(_ & _ & Top).
specialize(Apart base bytes b len Owned Seg).
unfold YS in Apart;unfold YA in Cell;apply Keep;lia.
Qed.

Lemma Yc4H {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->record_offset spec<>24 ->record_offset spec<>56 ->
Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yahi s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post Member A B Cell M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
pose proof(proj2 Slot)as Read;rewrite Cell in Read;injection Read as ->.
refine(YdQn s t s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret
Lay Post _ M eq_refl eq_refl T K V Run).
right;right;exists spec;refine(conj Member(conj(conj A B)(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
End Qbrq.

Module QDM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qbe QaB Qkh QT QX0 QU Qbd QaBE Qdl Qbg QLH QaD QrT QQ QcQ Qat Qv3 QOR Qab QbD Qag Q1r QWI QaG QaR QN Qaz QaO Qad Qam QaT Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma YSi {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->Yx t=Yx s ->
memaddrs t=memaddrs s ->be t=be s ->YZ t bs tx msg fence first owns.
Proof.
intros R Data D B.
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YsX s t bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yo;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Theorem Yewf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YeG s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run owns Rt.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YSi s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSi s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YaI1 entry z bs tx msg fence first O
(YgR en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(YbLx u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(YgR z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSi mid t _ _ _ _ _ _ Imid All D B).
Qed.
End QDM.

Module QAs.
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
Import QDM Qqa Qv3 Qac Qag QaR Qaq Qbo.
Open Scope N_scope.

 
Definition Yrk {F}(x y:state 64 F)bs tx msg fence first :=
forall owns,YZ x bs tx msg fence first owns ->
YZ y bs tx msg fence first owns /\
forall b len,owns b len ->w2n msg+176<=w2n b ->
forall p,YA b len p ->memory y p=memory x p.

Lemma YaoI {F}(x y:state 64 F)bs tx msg fence first:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
Yrk x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YSi x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma Yu6 {F}(x y:state 64 F)bs tx msg fence first:
Yl y=Yl x ->Yrk x y bs tx msg fence first.
Proof.
intro E;exact(YaoI x y bs tx msg fence first(f_equal(@Yx _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.

Lemma Ypv {F}(s x y:state 64 F)bs tx msg fence first:
Yrk s x bs tx msg fence first ->Yrk x y bs tx msg fence first ->
Yrk s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Lemma Yxg {F}(s t:state 64 F)bs tx msg fence first hp stop:
table_heap_frame s t hp stop ->Yrk s t bs tx msg fence first.
Proof.
intros Frame owns R;split;[exact(YsX s t bs tx msg fence first owns hp stop R Frame)|].
intros b len I L p W.
destruct Frame as[Ptr _ _ _ _ _ _ _ Keep].
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(Yc7 s hp h Ptr H)as Eq;subst h.
destruct(Bound b len I)as(_ & _ & End);unfold YA in W;apply Keep;lia.
Qed.
End QAs.

Module QaTf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaA Qf8 Qbe Qay7 Qbrq Quw QY QT QbC4 QaQ9 QaqP QU Qax Qdl Qbjx QQ Qa6 Qdc QeV Qab Qd7 QJz Qaf Qao Qaq6 QJ Qblz QeR Qag QbW QaG QQ3 QN Qaq Qar Qaz Qby QaO Qsz Qad Qa4 Qeu Qam Qng QaT QAy Qcd.
Import QAs Qb9 Qh5 QaBE QOR Qgr.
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

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->YfO s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem Yh30 {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\Yrk en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\Yrk en s bs tx msg fence first).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov & Rel);split.
- exact(YFd en s t tx msg Cov(YLg s t tx msg Data Dom Byte)).
- exact(Ypv en s t bs tx msg fence first Rel(YaoI s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YLg en en tx msg eq_refl eq_refl eq_refl)(Yu6 en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\YbS s bs tx /\YbT s tx /\
(forall spec,List.In spec tx_rows ->YfH s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YA msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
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
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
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
pose proof(YR3 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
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
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(YFd en z t tx msg Cov _)|refine(Ypv en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaCO z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(Yekr z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret
Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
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
pose proof(YR3 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(YFd en z t tx msg Cov _)|refine(Ypv en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY z bs tx msg fence first base X Tables RX)as Group.
pose proof(YaI1 z t bs tx msg fence first O Group(or_introl Buffer)
(proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I Bound p0 W;apply Words;right;pose proof(proj2 Order);unfold YA in W;lia. }
apply(Y20 z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(Ybxd z t bs pl rows n bo arr tx log builder msg fence first hp(YE bs)64
Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QaTf.

Module QbC9.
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
Import QGw QcA QY QZ Qbf Qaq QaO Qad Qng QeE.
Open Scope N_scope.

 
Lemma Yb2H {F}(s t:state 64 F)tx msg:
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
Yf4 s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Yfe s t tx msg.
Proof.
intros Tx Msg(hp & H & _ & Cap & _)D B G W.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split;[unfold Yj;apply W;rewrite Yq by lia;lia|].
assert(Pass:forall spec,call_mark spec ->YfH s tx spec ->YfH t tx spec).
{ intros spec Kind(q & r & Ptr & Slot & Row).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
exists hp,r;split;[unfold Yo;now rewrite G|split].
- assert(Off:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;rewrite W;[exact Slot|rewrite Yq by lia;lia].
- refine(Yed s t hp r Row D B _).
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
apply W;unfold YA in Cell;lia. }
intros(A & C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)).
Qed.
End QbC9.

Module QcGV.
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
Import QTS QGw QbC9 QcA QT Qah QU QRN QeO Qce QaK QbF Qap QaE Qcu QaV QQ Qbp QaH Qcf QJ Qac Qni QiU QN QEZ Qay.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Import Qatl.

 
Lemma Yg7n {F} (op:N) (Kind:List.In op Yapf)main(start a out:state 64 F)ev rec tx msg:
Ya0 a ev rec ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>Yfe a y tx msg /\Yf4 y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y in
(forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->
Yfe a y tx msg /\Yf4 y) ->
evaluate(Yz,a)=(None,out) ->Yfe a out tx msg.
Proof.
intros Live Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I & R & St).
split;[exact(Ygn a x y tx msg I(Ygl x y tx msg SF))|].
split;[apply(Yatx x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
destruct(Body h y r Visit Eq Eval Good)as(C & H).
split;[exact C|split;[exact H|]].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Range & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(Ygn a z out tx msg Qz _).
refine(Ygn z u out tx msg _(Ygl u out tx msg End)).
refine(Yb2H z u tx msg Tx Msg Range D B _ _).
+ apply Keys;cbn;tauto.
+ intros loc Hi;apply Words;lia.
Qed.

Local Example store_in_simple2:List.In 85 Yapf. Proof. now left. Qed.
Definition Yg9w {F}:=@Yg7n F 85 store_in_simple2.
End QcGV.

Module QHw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe QGw QbC9 QPb QaPe QcGV Qiw QcA QT Qah Qce QaK QZ Qap QaJ QaF QbV Qcu QaV Qbr QBT Qqw QQ QbZ QeV Qab Qd7 Qcf Qao QJ QaW Qac Qag Qd1 Qis QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition YO2 p:=Ysa p ||
match p with Store a e=>YuS[104]a e|_=>false end.
Definition YLi:=List.map strlit["warm_address";"is_account_alive";"get_account";
"move_ether";"emit_transfer_log";"htab_set"].
Definition YDh f:=arithmetic_reader 8 f ||
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f ||
bool_decide(f=strlit "to_address_masked") ||Ydv YLi f.
Lemma destruct_checked:YeM YO2 YDh opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma YaUS {F}(h x z:state 64 F)ev q r:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YO2 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->Yk5 x z.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(Ybi _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite Yq in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yvs:keeps_key(strlit "ev")Yme opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaqR:List.forallb Yeu YLi=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YbdW {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
(forall x y,mapped x ->Yk5 x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs L))Ev). }
refine(YEG opcode h P YO2 YDh M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YaUS h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(Y6K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
exact(Move x z Mx(YW9 x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.


 
Theorem YisH {F} main(start s t:state 64 F)ev rec tx msg lower:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->Yf4 s ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros M Stack Site Fetch Fr Gap Low Tx Msg Range Time Writers Run.
refine(Yg7n 255(or_intror(or_introl eq_refl))main start s t ev rec tx msg
Stack Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Low Tx Msg _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Eval in End.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as Gl.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact(proj1 Stack)).
enough(Yf4 y /\Yfe s y tx msg)by tauto.
refine(YbdW h y ev(fun u=>Yf4 u /\Yfe s u tx msg)r lower
(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx(G & D & B & W) (Hx & Rx).
split;[apply(Yatx x z);[now rewrite G|exact Hx]|].
exact(Ygn s x z tx msg Rx(Yb2H x z tx msg Tx Msg Hx D B ltac:(now rewrite G)W)).
- intros q f args x p ls rt v z In At Here(Hx & Rx).
exact(Writers h q f args x p ls rt v z Hit Eq In At Here Hx Rx).
- split;[apply(Yatx s h);[now rewrite Gl|exact Range]|exact(Ygl s h tx msg Eq)].
Qed.
End QHw.

Module QbzA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbOb QaCL Qlb QlG QY QT Qah QaEB QbaV Qax Qce QZ Qap QaE QQ QxN Qab Qf1 QfB Qaf Qao QJ QN QaiR QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.

 
Theorem YbqV input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
Yiy en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi[Low|HighA]Layout Run.
{ exact(YXr input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Hi Low Layout Run). }
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Ybef en t ret Me Run)as[Same|(x & b & ls & rt & v & y & At & E & Ex & Same)].
{ now rewrite(f_equal fst Same:memory t=memory en). }
assert(Here:YJ ProofBatch0082.QaEB.log_site(strlit "log_append")ProofBatch0082.QaEB.log_args)by(split;reflexivity).
pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QaEB.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QaEB.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QaEB.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YaNE input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:Yiy x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold YfF,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p).
{ intros p[->| ->];right;[exact HighA|rewrite Off;change(scratchStart<=w2n ev)in Pf;lia]. }
rewrite(f_equal fst Same:memory t=memory y).
rewrite(proj2(YaMg(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)
Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
exact(Keep a HighA).
Qed.
End QbzA.

Module QdtU.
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
Import Qay7 QbeE QaFT QaIt Qbrp QaCL QbzA Quw QcA QY QT QBm Qqa QZ Qap Qf7 QaE QQ Qab QfB QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YizQ input ctxt s0 k s en t ev rec tx msg hp ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->
YG ev ->YD en ev ->Ycp s ev rec ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
YcO6 s ev tx msg ->Yadw s en ev ->covered_step s en tx msg ->
YfO en tx ->Yf4 en ->
evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg /\ (forall tab,Yj s ev 136=Word tab ->
forall p,Yxm s tab ev p ->memory t p=memory en p).
Proof.
intros D start M Enter Fr Ev Packet H Msg Tx Seed Header Step Links(h & Ph & Lo & Max & Al)Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(Yc7 en h z Ph Z)as Id;subst z.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split.
- destruct(Y9r en t _ h ret(or_introl eq_refl)Me Ph Al Max Run)as(top & Stop & Align & More & Limit).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Ydte s en ev tx msg hp rec Fr Packet H Seed Header Cover)as Layout.
assert(Keep:forall p,record_word en tx msg p ->memory t p=memory en p).
{ intros p Watch.
refine(YXr input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max
(Ybxf en tx msg h Ph ltac:(lia)ltac:(lia)p Watch)_ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto. }
apply(YFd s en t tx msg Step).
intros u Pu;pose proof(Yc7 en h u Ph Pu)as Eq;subst u.
exists top;refine(conj Stop(conj More _)).
intros p W;left;exact(YgPn en t tx msg h Links Ph Dom Byte Keep p W).
- intros tab Pub p Cell.
destruct Packet as(tab' & ok & on & oo & oc & size & stride & Pub' & R & Order & Own & _).
rewrite Pub in Pub';injection Pub' as <-.
refine(YbqV input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max _ _ Run).
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Cell as[->|[->|B]];try(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y28 s ev hp tab ok on oo oc size stride H R Order p B)as[Low|High];[left|right];lia.
+ destruct Own as(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear).
destruct Header as(A & Words).
exists l,data,n,cap;rewrite A;split;[exact Slot|split].
* unfold YfF;rewrite !Words by(first[exact Slot|cbn;auto]);auto.
* refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros a[->| ->];apply Clear;[exact Cell|now left].
Qed.
End QdtU.

Module QaLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QaTf Qay7 QHw QdtU QbeE QaIt QaLQ Qiw QcA QY QT Qah QBm Qce Qap Qf7 QaE Qaj QQ Qab Qao QJ Qag Qaa QN QdY Qa3 QG Qad.
Import QaFT.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Definition YaUI {F}(s x:state 64 F)ev tx msg :=
covered_step s x tx msg /\ (forall tab,Yj s ev 136=Word tab ->
forall p,Yxm s tab ev p ->memory x p=memory s p).

Lemma Ydri {F}(s x y:state 64 F)ev tx msg:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YaUI s x ev tx msg ->YaUI s y ev tx msg.
Proof.
intros D A B(Cov & Cells);split.
- exact(YFd s x y tx msg Cov(YLg x y tx msg D A B)).
- rewrite(f_equal fst D:memory y=memory x);exact Cells.
Qed.

Lemma YcNX input ctxt s0 k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->YG ev ->YD h ev ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->YcO6 s ev tx msg ->Yadw s x ev ->
sourceBase<=w2n bs ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->YJ q(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YaUI s x ev tx msg ->Yf4 z /\YaUI s z ev tx msg.
Proof.
intros D start Root Fr Ev H Msg Tx Packet Seed Header Floor Tables Trail Here En Call Pre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs At))Ev)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Tables as((top & old & fresh & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _) & _ & _ & Links).
assert(Range:Yf4 y).
{ exists top;split;[exact Ptr|split;[lia|exact(conj Hi A)]]. }
destruct(Ydri s x y ev tx msg eq_refl eq_refl eq_refl Pre)as(Cov & Cells).
destruct(YizQ input ctxt s0 k s y z ev rec tx msg hp v D M
(Yn _ _ _ _ _ _ Root Into)Fr Ex Packet H Msg Tx Seed Header Cov
(Y3O x y tx eq_refl eq_refl eq_refl(marked_links x tx Links))Range Call)as(Post & Keep).
destruct(Y9r y z _ top v(or_introl eq_refl)Mx Ptr A Hi Call)as(fin & Stop & Align & More & Limit).
split;[exists fin;split;[exact Stop|split;[lia|exact(conj Limit Align)]]|].
split;[exact Post|intros tab Pub a Cell].
exact(eq_trans(Keep tab Pub a Cell)(Cells tab Pub a Cell)).
Qed.
End QaLS.

Module QbwF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qiq QjC Qcp QT Qdd Qau Qax QaD2 Qaj Qss Qj5 QQ QbZ Qdc Qn5 Qai QcrO Qaf QJ QV8 Qaa QN QlF QG.
Open Scope N_scope.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(YaE observe_account_witness YlE)(functions guestAst)=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example opcode_scratch_checker:
excludes_site YB3 neutral opcode=true /\
check_live false opcode=true /\YpF opcode.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst evaluate.

Theorem YjRj {F}(en st:state 64 F)cap:
code en=Yi ->YdS cap(globals en) ->
reached opcode en after_block_read st ->YdS cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & Mark).
destruct opcode_scratch_checker as(Stable & Live & Safe).
exact(YdlV opcode en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.



Theorem YkQE input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start opcode en ->
reached opcode en after_block_read s ->scratchStart<=w2n a ->
YdS(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Pro Read)as Visit.
destruct(YjRj en s(w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(YgLd start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Yb1i YNf 64 Small eq_refl _ _ D)as Init.
destruct(Yb7E YNf 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(YadZ input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.


Theorem YbFC input ctxt initial k en a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start opcode en ->scratchStart<=w2n a ->
YdS(w2n a)(globals en) ->
forall root s t result,reached opcode en root s ->
evaluate(root,s)=(result,t) ->lower<=clock t ->YQ3 root s a.
Proof.
intros D start U P At High Order root s t result Site Run Cut x y rv Path Read.
exact(YkQE input ctxt initial k en x y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Path Run Read))
At(Yn _ _ _ _ _ _ Site Path)High Order Read).
Qed.
End QbwF.

Module Qax4.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QbwF QbeE QY QT QwI Qau QaK QZ Qaj QQ QbZ QbS Qn5 Qai QJ Qac Qaa QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).



Definition YdyZ(ev l p:word 64):=
p=(ev+n2w 88)%w \/exists i,List.In i[0;8;16] /\p=(l+n2w i)%w.

Lemma YE1 {F}(s t:state 64 F)ev l:
Yj s ev 88=Word l ->
(forall p,YdyZ ev l p ->memory t p=memory s p) ->Yadw s t ev.
Proof.
intros Slot Keep;split;[apply Keep;now left|].
intros q Q i I;rewrite Slot in Q;injection Q as <-;apply Keep;right;exists i;auto.
Qed.

Definition Yb6M(ev rec l p:word 64):=
YdyZ ev l p \/p=(ev+n2w 136)%w \/
(scratchStart<=w2n p /\w2n rec<=w2n p /\w2n p+8<=w2n ev).

Lemma Ydy0 input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached main start Yz o ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,Yb6M ev rec l p ->scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w) /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YQ3 q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N & ((Exec & Packet & Bank & Slot) & _) & _)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Yy5 boot o lower M(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct Packet as((tab & keys & nodes & ord & max & size & stride & _ & _ &
(Low & O & Nk & Kt & Te) & (l0 & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct(YaJ _ _ _ N)as(((Pf & Roof & _) & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Band:w2n sp<=w2n p /\scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w)).
{ destruct Watch as[[->|(i & I & ->)]|[->|(Hp & Rp & Ep)]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now left]].
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|left;lia]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now right]].
- split;[lia|split;[exact Hp|left;exact Ep]]. }
destruct Band as(Below & Hi & Place);split;[exact Hi|split;[exact Place|]].
apply(YbFC input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
End Qax4.

Module QaLT.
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
Import Qax4 QY QBm Qap Qf7 QjA Qaq Qad.
Open Scope N_scope.

 
Lemma YcNW {F}(s:state 64 F)ev rec l hp tab a:
Ycp s ev rec ->YG ev ->Yo s hp ->
Yj s ev 88=Word l ->Yj s ev 136=Word tab ->
Yxm s tab ev a ->
Yb6M ev rec l a \/
exists b len,Yef s ev b len /\YA b len a.
Proof.
intros P Fr H Slot Pub Cell.
pose proof P as(tab0 & ok & on & oo & oc & size & stride & Pub0 & R & Order & Own & Rec & Head & _).
rewrite Pub in Pub0;injection Pub0 as <-.
destruct Cell as[->|[->|B]];[left;left;now left|left;right;now left|].
destruct(Y28 s ev hp tab ok on oo oc size stride H R Order a B)as[Low|High].
- right;refine(YIC s ev rec hp a(Yev s ev rec P)Fr H _ Low).
left;exists tab;exact(conj Pub(or_intror(or_intror B))).
- left;right;right.
destruct Own as(l' & data & n & cap & Read & _ & _ & Gap & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct Order as(Lo & ON & NK & KT & TE).
destruct B as[Header|(ns & c & Small & V & C & Range)];[lia|].
destruct R as(keys & nodes & ord & pos & next & root & tag & cap' & (_ & Hd & Lay & _) & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(VN:Yj s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-.
destruct Place as[(_ & -> & _)|(_ & _ & End & h & Ptr & Bound & Max)].
+ lia.
+ change(w2n h<=scratchStart)in Max.
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
End QaLT.

Module Qbdr.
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
Import QdV QaA QGw Qbb QY QT QU QlY QEb QZ QaI QdL QQ Qac QbW Qmy Qayq Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma YbVn {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh /\Yaj s tx(record_offset spec)(Yv item)) ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yv item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
Yfe s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YjU en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yv item<>Yv q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(YadE old fresh item q(proj1(YNg _ _ ND))Old Iq).
- intro E;apply(YadE(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
refine(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member _ Sl(proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.

Lemma YdlB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset spec)name,s)=(None,t) ->
Yfe s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(YbVn s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma YbDA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yfe s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(YbVn s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qbdr.

Module QaLU.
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
Import Qi7 QdV QaB QGw Qbdr Qbzv Qcp Qas QT QU Qan Qaj QRr Qg6 QMX QQ QbZ Qsk Qn5 QKg Q0P Qab Qai Qip QJ Qac Qaa Qbf QaG QKO QN QG QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).

Definition YFx(s t:state 64 F):=RM t /\Yfe s t tx msg.
Lemma Yahk(s t:state 64 F):RM s ->Yl t=Yl s ->YFx s t.
Proof. intros R E;exact(conj(proj1(YaQw bs pl rows n bo arr tx log builder msg fence first s t R E))(Ygl s t tx msg E)). Qed.
Lemma Y0d(s u t:state 64 F):YFx s u ->YFx u t ->YFx s t.
Proof. intros(_ & A)(B & C);exact(conj B(Ygn s u t tx msg A C)). Qed.
Lemma Ybjx(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YFx s t.
Proof. intros A B H D E Keep;exact(conj B(Y9V s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma YgPr phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YFx s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(YdlB s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YFx.
Local Abbreviation Move:=Yahk.
Local Abbreviation Join:=Y0d.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YkAg(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YbDA mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YdQt(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(YgPr true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgPr false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YkAg marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem YaSV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YFx bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(YFx bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(Yahk bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y0d bs pl rows n bo arr tx log builder msg fence first s u v A
(Yahk bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y0d bs pl rows n bo arr tx log builder msg fence first s u v A
(Ybjx bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Y0d bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YdQt bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(YhW s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ybjx bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QaLU.

Module QbOH.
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
Import Qbe QaLU QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa QUA QaG QKO QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import ListNotations.
Theorem Yfpg input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
YFx bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:YFx bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(Yahk bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(Y0d bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(YdQt bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _
x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(YhW en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(YwJ input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ybjx bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(YTK input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(Y0d bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp & _ & _ & _ & Hp & _).
pose proof(YPP y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with |- YFx _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(Y0d bs pl rows n bo arr tx log builder msg fence first y last fin _
(Yahk bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(Ybjx bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.

Import Qa4g Qhk Qa6 Qae.
Theorem Yfpa input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,Yah bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
Ya en(strlit "addr")key ->YdG en bs pl rows n bo arr tx log builder msg fence first ->
YdG t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(YdVv input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Yh2 y);assumption.
Qed.
End QbOH.

Module QcGW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 Qh1 QjY Qas QHj QeL QT Qke QZ Qm4 Qp1 QSV Qeg QZq QQ QWY QbS Qer QQy Qgf Qrq QJ QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Lemma YfPq {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key bd ls rt v:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s(strlit "stack_pop")[]bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)).
Proof.
intros Ms(N & Ix & LF & LH)Entry Body.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(YaKc(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s root stack ev rec tail l bs tx msg fence first Ms N(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj Lx Cx)Entry Body Logic.I)as(Lz & Cz).
destruct(YjI(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s o ev rec(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Ms Fr Gap Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj(proj1 Lx)Ox)Entry Body Logic.I)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YfPm {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key es bd ls rt v:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s(strlit "to_address_masked")es bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)) /\v=ValWord(ev+n2w 240)%w.
Proof.
intros Ms(N & Ix & LF & LH)Entry Body.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Entry as(vs & A & L & _).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(Ybhc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(Yi0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YbeX(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
split;[|reflexivity].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Ycle {F} (s z o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p:
Yd9(effect_function YcE 2)p=true ->
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(p,s)=(None,z) ->
mapped z /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z.
Proof.
intros C M(N & I & LF & LH)E.
destruct(YaJ _ _ _ N)as((Fr & _) & _).
pose proof(YsC s z o root stack ev rec tail l bs tx msg fence first p 2 None C M N I E Logic.I)as J.
pose proof(Yqa p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first C M Fr(conj(proj1 LF)LH)E Logic.I)as K.
pose proof(YrN p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b C M Fr LF E Logic.I)as L.
exact(conj(YP _ _ _ _ E M)(conj N(conj J(conj L(proj2 K))))).
Qed.
End QcGW.

Module Qbgi.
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
Import Qnr QaB QjY QGw Qbdr Qasz Qas QY QT QU QE7 QcK Qap QaE QQ QbS Qbq Qac QbA Qbs QaG QN Qar QaO QcZ Qhz Qbm.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.


Definition Ycdy {F}(s t:state 64 F)tab addr:Prop:=
Yl t=Yl s \/
exists en fin rv,Yl en=Yl s /\Yl t=Yl fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")addr /\Ya en(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin).

Lemma Yd4y {F}(s t en fin:state 64 F)tab addr:
Yl en=Yl s ->Yl t=Yl fin ->
Ycdy en fin tab addr ->Ycdy s t tab addr.
Proof. unfold Ycdy;intros E Fm;rewrite <-E,Fm;trivial. Qed.

Lemma YbAW {F}(s t:state 64 F)ev r addr ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Ycdy s t(Yv r)addr.
Proof.
intros Fr M Ev S168 Addr Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
right;exists en,fin,rv;exact(conj eq_refl(conj(eq_trans EndFrame Inner)(conj eq_refl(conj eq_refl(conj eq_refl SetCall))))).
Qed.

Lemma YfhR {F}(s t:state 64 F)ev r addr c ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Ycdy s t(Yv r)addr.
Proof.
intros Fr M Ev S168 Addr C Run.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
exact(Yd4y s t en fin _ _ eq_refl(eq_trans EndFrame Inner)
(YbAW en fin ev r addr rv Fr M Ev S168 eq_refl WCall)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;now left.
Qed.

Lemma Yfso {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yfe s t tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr C E Post.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yd4y s t en z _ _ eq_refl Ft
(YfhR en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(Ygl s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(Yj s msg 152=Word(Yv item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YbVn s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End Qbgi.

Module QcZJ.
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
Import QjY QGw Qbdr QJt Qbgi Qas QY QT QU QcK QZ QQ QbS QeR QaG QnA QN Qar Qaxt QaO Qbm Qae.
Import QVG Qhk Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YitO {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YdG t bs pl rows n bo arr tx log builder msg fence first /\Yfe s t tx msg /\
(forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YfhN s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_ & Post & It).
pose proof(YfhJ s t ev bs pl rows n bo arr tx log builder msg fence first(YE bs)a _ rv
Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YbAW s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(Ygl s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(Yj s msg 152=Word(Yv item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YbVn s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QcZJ.

Module QaCM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QGw QbOH QHw QcGW QcZJ Qiw QdP QcA QeL QT QU Qfq QxC Qan QaK QZ Qcw Qnf QQ Qex QbS Qer Qab Qai QjK Qd9 Qao QJ QeR QfY Qac Qag Qbs Qi8 Qaa QaG QN Qa3 QG Qae.
Import Qhk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Import ListNotations.
Definition YamF:=Eval cbv[Qex.site Yh guestFn_op_selfdestruct body]in Qex.site[right_seq;nested;nested;nested;nested;right_seq;right_seq]opcode.

Import Qbe QLW Qy3 Qij QhY QY QaE.
Lemma Ygzv {F}(m d:state 64 F)ev args:
mapped m ->YD m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay x H1 H2.
destruct(YcW m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qy3.charge_lookup)as ->.
rewrite(f_equal(@memory 64 _)Eq:memory d=memory z).
exact(proj2(YI8(set_locals ls(dec_clock m))z ev v A Run)x H1 H2).
Qed.

Lemma Yeoo {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site f args ->
List.In f YLi ->
exists d,mapped d /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
Ya d(strlit "beneficiary")(ev+n2w 240)%w /\
(forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h YamF d /\lreach YamF d site x.
Proof.
intros M B At Here Kind.
apply Yew in At;destruct At as[[-> _]|[No|(s & Stat & Pop)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms & Bs);clear Ck end.
apply Yhi in Pop;destruct Pop as[[-> _]|(p & ls & rt & v & z & En & Call & Sh & Rt & Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(YfPq s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var(strlit "bv")v(set_locals(locals s)z))in *.
assert(M1:mapped u)by exact(YP _ _ _ _ Call Ms).
apply Yhi in Mask;destruct Mask as[[-> _]|(p1 & ls1 & rt1 & v1 & z1 & En1 & Call1 & Sh1 & Rt1 & Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YfPm u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2 & ->).
set(w:=set_var(strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in *.
assert(M2:mapped w)by exact(YP _ _ _ _ Call1 M1).
apply Yhi in Read;destruct Read as[[-> _]|(p2 & ls2 & rt2 & v2 & z2 & En2 & Call2 & Sh2 & Rt2 & Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(YAp w z2(strlit "is_warm_address")_ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2)En2 Call2)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D & _ & Byte & _).
apply Qnf.lreach_dec in Gas;destruct Gas as[[-> _]|(cost & Cost & Ax)];[contradiction|].
set(y:=set_var(strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in *.
assert(My:mapped y)by exact(YP _ _ _ _ Call2 M2).
assert(Eq:Yx y=Yx w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(Y2J o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:Ya y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold Ya,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply Yew in Ax;destruct Ax as[[-> _]|[No|(m & Adj & Debit)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm & Bm);clear Ck end.
assert(Am:Ya m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold Ya;rewrite(YeV(strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity)None m Adj(or_introl eq_refl));exact Ay end. }
apply Yew in Debit;destruct Debit as[[-> _]|[No|(d & Pay & Next)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:Yd9(effect_function YcE 2)q=true)by(vm_compute;reflexivity);
destruct(Ycle m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md & Bd);clear Ck end.
assert(Ad:Ya d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold Ya;rewrite(YeV(strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity)None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h YamF d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as <-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p YamF);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _(lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(Yac _ _ _ _(lrs _ _ _ _ _ _ P5(l_seqr p YamF m d Pay)))
end end end. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _(conj Path Next))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:YD s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:YD u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:YD m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
pose proof(proj2(YZU s ev(strlit "stack_pop") []1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I))as PopW.
pose proof(proj2(YZU u ev(strlit "to_address_masked")_ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I))as MaskW.
assert(Hs:memory s=memory h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(f_equal fst(Ydf _(YbP 8)q ltac:(vm_compute;reflexivity)h s _(proj1 M)Stat))end. }
assert(Hm:memory m=memory y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(f_equal fst(Ydf _(YbP 8)q ltac:(vm_compute;reflexivity)y m _(proj1 My)Adj))end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:YKO ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(Ygzv m d ev _ Mm Em Pay loc(Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),Hm.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),Hs;reflexivity.
Qed.

Lemma destruct_warm_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x /\
Ya x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B At Here.
destruct(Yeoo h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here(or_introl eq_refl))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold YamF in Next.
apply Yew in Next;destruct Next as[[-> _]|[Branch|(later & _ & No)]];[contradiction| |].
2:{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
apply YFo in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(call_leaf _ _ _ _ _ Step)as(-> & ->).
exact(conj Bd(conj Ad(eq_sym(proj2 Here)))).
- exfalso;refine(YnX _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.


Lemma YcOm {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n YF<=w2n bs ->
Ya x(strlit "beneficiary")(ev+n2w 240)%w ->
QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yf4 z /\Yfe x z tx msg /\
YdG z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n Yy<=w2n p ->memory z p=memory x p).
Proof.
intros Mx Bx Floor Addr En Run.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YitO y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run)as(R & W & High).
refine(conj _(conj(Ygn x y z tx msg(Ygl x y tx msg eq_refl)W)(conj R High))).
destruct(proj1 R)as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.

Lemma YitT {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n YF<=w2n bs ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yf4 z /\Yfe x z tx msg /\
YdG z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n Yy<=w2n p ->memory z p=memory x p).
Proof.
intros M B Floor At Here En Run.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(YcOm x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Bx Floor Addr En Run).
Qed.

Theorem Yiss {F} main(start s t:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.tl YLi) ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros M Site Fetch B Floor Time Writers Run.
pose proof B as(N & (X & _) & (Stack & RM & _) & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct RM as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
assert(Range:Yf4 s).
{ exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]]. }
change(w2n hp<=scratchStart)in Lim.
refine(YisH main start s t ev rec tx msg lower M Stack Site Fetch Fr Gap
(Ycz s ev rec(proj1 X))ltac:(lia)ltac:(lia)Range Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
- destruct(YitT h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z
(path_mapped _ _ _ _ M Hit)(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here En Call)as(H & R & _).
exact(conj H(Ygn s x z tx msg Rx R)).
- exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound).
Qed.

Lemma YRM {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n YF<=w2n bs ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
YdG x bs pl rows n bo arr tx log builder msg fence first /\Ya x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B Floor At Here.
destruct(Yeoo h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here
(or_intror(or_introl eq_refl)))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold YamF in Next.
apply Yew in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
assert(Post:YdG u bs pl rows n bo arr tx log builder msg fence first /\Ya u(strlit "beneficiary")(ev+n2w 240)%w).
{ destruct(Yano _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(YcW d u None _ _ Call)as(p & ls & rt & v & z & En & Run & Eq & Loc).
destruct(YcOm d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & _ & R & _).
split;[apply(Yh2 z);[exact R|exact(f_equal(@Yx _)Eq)|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)]|].
unfold Ya;rewrite Loc;exact Ad.
- destruct Bd as(_ & _ & (_ & R & _) & LH).
exact(conj(proj1 LH)Ad). }
apply Qnf.lreach_dec in Later;destruct Later as[[-> _]|(orig & _ & Alive)];[contradiction|].
apply Yhi in Alive;destruct Alive as[[-> ->]|(p & ls & rt & v & z & _ & _ & _ & _ & No)].
- destruct Post as(R & Key).
split;[apply(Yh2 u);[exact R|reflexivity|reflexivity|reflexivity]|].
split;[|exact(eq_sym(proj2 Here))].
exact(YaVQ u u(strlit "originator") (strlit "beneficiary")orig _ ltac:(discriminate)Key).
- exfalso;refine(YnX _ _ _ _ _ _ _ No Here);vm_compute;reflexivity.
Qed.


Theorem YfO5 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f(List.tl(List.tl YLi)) ->lreach opcode h site x ->YJ site f args ->
Yf4 x ->Yfe s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yf4 z /\Yfe s z tx msg) ->
evaluate(Yz,s)=(None,t) ->Yfe s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Floor Time Writers Run.
refine(Yiss main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YRM h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh
(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here)as((R & Cache & I) & Addr & ->).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ Mh Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
destruct(YaJ _ _ _(proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YdD x y bs tx eq_refl I)as(Tx & Bl).
destruct(Yfpg input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Call Bound Floor(ev+n2w 240)%w(or_introl(conj Tx(conj Hi Fit))) (or_introl(conj Bl(conj Hi Fit)))eq_refl
(Ycd x y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Post & W).
split;[|exact(Ygn s x z tx msg Rx(Ygn x y z tx msg(Ygl x y tx msg eq_refl)W))].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QaCM.

Module QcZK.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QHw QaCM Qaf6 QdP QY QT Qah QU Qce QxC Qan QZ QaE Qnl Qhk Qay3 Qnf QQ Qex QbS Qbq Qao QJ Qac Qag Qbs Qi8 QN Qa3 QcZ Qhz Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition destruct_alive:=Eval cbv[Qex.site YamF]in Qex.site[right_seq;nested]YamF.

Lemma Yith(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yxz o ev msg bs ->w2n YF<=w2n bs ->
lreach opcode h site x ->YJ site f args ->List.In f(List.tl YLi) ->
exists y key,mapped y /\YdG y bs pl rows n bo arr tx log builder msg fence first /\
Ya y(strlit "beneficiary")(ev+n2w 240)%w /\Ya y(strlit "originator")key /\
YcL bs key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B(pm & key & Ptr & Cell & Key & Loc)Floor At Here In.
destruct(Yeoo h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold YamF in Next.
apply Yew in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(YnX _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(YP _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N & (_ & _ & Obs) & ((Act & _) & R & _) & LH).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Eu:YD u ev).
{ unfold YD in *.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(Yao _ _(proj1 active_writer_table)(q,d)(proj1 Md)eq_refl None u Warm);exact Act end. }
assert(Post:YdG u bs pl rows n bo arr tx log builder msg fence first /\
Ya u(strlit "beneficiary")(ev+n2w 240)%w /\Yj u msg 32=Yj d msg 32 /\
(forall p,w2n Yy<=w2n p ->memory u p=memory d p)).
{ destruct(Yano _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(YcW d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(YcOm d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split;[apply(Yh2 z);[exact J|exact(f_equal(@Yx _)End)|exact(f_equal(@memaddrs 64 _)End)|exact(f_equal(@be 64 _)End)]|].
split;[unfold Ya;rewrite Locals;exact Ad|].
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(J & Au & Msg & High).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Pu:Yj u ev 112=panSem.Word pm).
{ unfold Yj;rewrite High,Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:Yj u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold Yj;rewrite Keep,(f_equal(@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Fit & Cap & _).
change(w2n hp<=scratchStart)in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n Yy)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,Yq in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qnf.lreach_dec in Later;destruct Later as[[-> _]|(orig & LoadOrig & Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _(pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(YeC u ev 112 pm Eu(Yca u ev 112 Mu Fr ltac:(lia)eq_refl)Pu)as Get.
change(eval u(Op asm.Add[Yf3 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists(set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(Yh2 u);[exact J|reflexivity|reflexivity|reflexivity]|]].
refine(conj _(conj _(conj Key(conj _ Alive)))).
3:{ unfold YamF in Path.
lazymatch type of Path with reached _ _(Seq ?q(Dec ?name ?sh ?e ?tl))_=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl))end. }
- exact(YaVQ u u(strlit "originator") (strlit "beneficiary") (ValWord key)_ ltac:(discriminate)Au).
- exact(Ybsi u u _ _).
Qed.
End QcZK.

Module Qaw7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QdV QaB QarH QT QU Qa4g Qan QW9 Qaj QN1 QNr QRr Q4c QKh Qhk QrT QQ QbZ Qa6 QKg Qcik Qab Qai Qip QJ QaO4 QeR QfY Qac Qbs Qaa Qbf QaG QN QG Qaz QaO Qad Qbo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem Yk3j input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R st ->YXW st tx ->YV0 st bs target ->YfC st tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start At0 U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(YoL _ _ st last target rv(reached_root block_lookup_tail st) (proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply Ycd;[exact Eq|exact Tables]|exact(conj(YiI st last _ _ Eq Cache)(YdD st last _ _ Eq(conj Acc(Ya4o st bs target Block))))].
- pose proof(Ycd st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YcSO en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YCK st en bs target Entry Block)Me Key Mark)as(Rf & Bf).
pose proof(Yaqe en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y0B st en tx Entry Acc)Me Mark)as Af.
pose proof(Ya2p en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YiI st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(YdVy input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.Yn _ _ _ _ _ _ At0 AtW)U P(Ycd fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdD fin before _ _ Next(conj Af Bf))(YiI fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply Ycd;[exact Exit|exact Rw]|exact(conj(YiI done_ last _ _ Exit Cw)(YdD done_ last _ _ Exit Iw))].
Qed.

 
Theorem Yk3p input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock result ->w2n YF<=w2n bs ->
let buf:=YE bs in
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx buf ->Y7S true ex tx target ->YV0 ex bs target ->
Yah bs tx ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
Yak result bs pl rows n bo arr tx log builder msg fence first /\YfC result tx buf /\YbS result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C A B Order Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaB(YdR 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached QG.entry_call start(Ymp(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(Ymp(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yl mark=Yl ex)by reflexivity.
assert(Ca:YfC after tx buf).
{ exact(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yang true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJd true ex mark tx target Entry A)Mm Addr Mark)as(Ra & Aa).
pose proof(Yapz mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YCK ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj(YbG4 false after tx target Aa)(Ya4o after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yang false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJd false after m tx target Fm Aa)M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yapz m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YCK after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya4 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(Yk3j input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.Yn _ _ _ _ _ _ At Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
Qed.

 
Theorem Yaar input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->w2n YF<=w2n bs ->
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->YbS s bs tx ->
Yah bs tx ->Ya s(strlit "addr")target ->YdQ s bs tx target ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YfC t tx buf /\YbS t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YfC u tx buf /\YbS u bs tx).
change(R t).
refine(YKR input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(Ycd u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(YiI u v _ _ E Cu)|exact(YdD u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(YHi u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(YaWJ u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(YaDq u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach Eq AddrP(Re & Ce & Ie)OptRun.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
destruct Mode as[(High & Fit)|(A & B)].
2:{ exact(Yk3p input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce
(YJd true s en tx target Eq A)(YCK s en bs target Eq B)Order(AddrP target Addr)OptRun). }
exact(YdVv input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End Qaw7.

Module QcZL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Quw QY Qjc QT QU QZ QQ QbW Qmy Qbf QaG QN Qaq Qar Ql2 QaO Qad Qeu Qbm Qng QaT QeE.
Import QxQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qbb QaxT QaNT.

Definition Yc1b {F}(s:state 64 F)bs tx tab:Prop:=
Yj s bs 72=Word tab \/Yj s tx 8=Word tab \/Yj s tx 40=Word tab.

Lemma YgAx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YbT s tx ->YfO s tx ->Yc1b s bs tx tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
YbT t tx /\YfO t tx.
Proof.
intros Tables Order(St & Cr)Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Pick:exists r,List.In r((old++fresh)++warm) /\Yv r=tab /\
(List.In r old \/exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
Yj s tx(record_offset spec)=Word(Yv r))).
{ destruct Field as[B|T0].
- destruct(Ybg s bs(block_rows++[YaC])old YaC Block
ltac:(apply in_or_app;right;cbn;auto))as(p & r & z & Eq & ((_ & Sc) & _)).
assert(In:List.In r old)by(rewrite Eq;apply in_elt).
exists r;split;[apply in_or_app;left;apply in_or_app;auto|].
change(Yj s bs 72=Word(Yv r))in Sc;split;[congruence|auto].
- assert(Spec:exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\Yj s tx(record_offset spec)=Word tab).
{ destruct T0 as[A|A];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];cbn[tx_rows List.In record_offset];auto 10. }
destruct Spec as(spec & I & Off & Cell).
destruct(Ybg s tx tx_rows fresh spec Tx I)as(p & r & z & Eq & ((_ & Sc) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|].
split;[congruence|right;exists spec;auto]. }
destruct Pick as(r & Ir & <- & Place).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold Yj;apply(W _ _ _ L Le End(proj1(YeZ _ _)Away _ _ Own)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YJ9 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yhg s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->(record_offset spec=24 \/record_offset spec=56) ->YfH s tx spec ->YfH t tx spec).
{ intros spec Member Offset(cap & q & P & Slot & Row).
unfold Yo in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybg s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(InFresh:List.In actual fresh)by(rewrite Eq;apply in_elt).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));congruence).
subst actual.
assert(Apart:Yat(YV q)r).
{ destruct Place as[Old|(tag & Tag & Off & FieldR)].
- apply(proj2 Group r q Ir Iq);intro Same.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND.
apply(YcY1 _ _(Yv r)ND);[apply in_map;exact Old|rewrite Same;apply in_map;exact InFresh].
- refine(Ya84 s bs pl rows n bo arr tx log builder msg fence first hp tag spec r q
Tables H Tag Member _ FieldR Ready Slot(proj1 Row)).
intros ->;lia. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)Apart b len Seg)C).
}
split;[refine(Keep _ _ _ St)|refine(Keep _ _ _ Cr)];cbn[tx_rows List.In record_offset];auto 10.
Qed.
End QcZL.

Module QaBn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qf8 Qbe QaB Qkh QT QX0 QU Qbd QaBE Qdl Qbg QLH QaD QrT QQ QcQ Qat Qv3 QOR Qab QbD Qag Q1r QWI QaG QaR QN Qaz QaO Qad Qam QaT Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Import Qar QcZL Quw QY QZ QUA Q39 QPV Qeu Qng.

Definition Yb5H {F}(x y:state 64 F)tx msg:Prop:=
Yj y msg 32=Yj x msg 32 /\YbT y tx /\YfO y tx.

Lemma YaCS {F}(x y z:state 64 F)tx msg:
Yb5H x y tx msg ->Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->
Yb5H x z tx msg.
Proof.
intros(E & Order & St & Cr)Data D B.
pose proof(f_equal fst Data:memory z=memory y)as W.
split;[unfold Yj;rewrite W;exact E|split].
- unfold YbT,Yj;rewrite W;exact Order.
- split;[eapply YAf;[| | |exact St]|eapply YAf;[| | |exact Cr]];assumption.
Qed.

Theorem Yf3i {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YbT s tx ->YfO s tx ->Yb5H s t tx msg.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Order Links.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YaCS s s t tx msg(conj eq_refl(conj Order Links))Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YPP s en _ _ _ _ _ _ _ _ _ _ _ _ Prefix Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YPP en entry _ _ _ _ _ _ _ _ _ _ _ _ Pre eq_refl eq_refl eq_refl)as Re.
destruct(evaluate_invariants _ _ _ _ Make)as(Dz & _ & Bz & _).
pose proof(Yatw entry z _ _ _ _ _ _ _ _ _ _ _ _ Re Lo Floor Gz Dz Bz Around)as Ck.
destruct(YaCS s s entry tx msg(conj eq_refl(conj Order Links))Before De Be)as(MsgE & Oe & St & Cr).
assert(He:Yo entry hp)by(unfold Yo;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Ptr).
assert(Hz:Yo z hp)by(unfold Yo;rewrite Gz;exact He).
destruct(YSg entry z bs pl rows n bo arr tx log builder msg fence first
hp hp buf 64 Re He Hz(N.le_refl _) (or_introl(active_key_region _ _ _ _ _ _ _ _ _))Floor Dz Bz
ltac:(intros a _ Out;apply Around;lia))as(Cells & Transfer).
assert(Z:Yb5H s z tx msg).
{ split;[unfold Yj;rewrite Around;[exact MsgE|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|split].
- apply(Yhg entry z tx Oe);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10. }
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
pose proof(YPP z u _ _ _ _ _ _ _ _ _ _ _ _ Ck eq_refl eq_refl eq_refl)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YkP u mid 40 "k" tx _ buf(proj1 Mu)Ts Slot Key Write)as(e & f & v & T & K & V & E & Call & Fm).
assert(Me0:mapped e)by(unfold mapped;rewrite(f_equal code E:code e=code u),(f_equal memaddrs E:memaddrs e=memaddrs u);exact Mu).
pose proof(YPP u e _ _ _ _ _ _ _ _ _ _ _ _ Ru
(f_equal(@Yx F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as R0.
destruct(YaCS s z e tx msg Z(f_equal(@Yx F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as(M0 & O0 & L0).
assert(Slot0:Yc1b e bs tx(Yv item)).
{ right;right;unfold Yj;rewrite(f_equal memory E:memory e=memory u);exact(proj2 Slot). }
destruct(YgAx e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 O0 L0 Slot0 Me0 T K V Call)as(W & _ & Rest).
pose proof(YaCS s f mid tx msg(conj(eq_trans W M0)Rest)
(f_equal(@Yx F)Fm)(f_equal(@memaddrs 64 _)Fm)(f_equal(@be 64 _)Fm))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YaCS s mid t tx msg Imid All D B).
Qed.
End QaBn.

Module QaBH.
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
Import QdV QaA Qbpm QaV2 Qas QY QT QU Qqa QZ QQ Qn5 QfY Qac QaG QN Qaq QaO Qad Qvr.
Import Qbf Qag QaBn QcZL Quw Qbb QlY QaOF QbW Qar Qbm Qng Qeu QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YR bs pl rows n bo arr tx log builder fence first).


Definition YaI5(s t:state 64 F):Prop:=
RM t /\(YbT s tx ->YfO s tx ->Yb5H s t tx msg).

Lemma paid_trans(s u t:state 64 F):YaI5 s u ->YaI5 u t ->YaI5 s t.
Proof.
intros(_ & A)(T & B);split;[exact T|intros O L].
destruct(A O L)as(W & Ou & Lu);destruct(B Ou Lu)as(V & Rest);exact(conj(eq_trans V W)Rest).
Qed.

Lemma paid_frame(s t:state 64 F):RM s ->Yl t=Yl s ->YaI5 s t.
Proof.
intros R E;split;[exact(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros O L;exact(YaCS s s t tx msg(conj eq_refl(conj O L))
(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
Qed.

Lemma Ycu0(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YaI5 s t.
Proof.
intros R T H D B Keep;split;[exact T|intros Order(St & Cr)].
destruct R as(q & old & fresh & warm & P & _ & _ & A & C & E & G & J & _ & _ & _ & Tx & _ & Group & _).
pose proof(Yc7 s hp q H P)as Eq;subst q.
destruct T as(stop & os & fs & ws & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tt & _ & Gt & _).
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
split;[apply(Yhg s t tx Order);intros spec I;exact(Cells _(Fit spec I))|].
assert(Transfer:forall spec,List.In spec tx_rows ->YfH s tx spec ->YfH t tx spec).
{ intros spec I(h & r & Ph & Slot & Tr).
pose proof(Yc7 s hp h H Ph)as Eq;subst h.
assert(SlotT:Yj t tx(record_offset spec)=Word(Yv r))by(now rewrite Cells by exact(Fit spec I)).
exists stop,r;split;[exact Pt|split;[exact SlotT|]].
assert(Mid:YaM t hp r).
{ apply(Yed s t hp r Tr D B).
destruct(Ybg s tx tx_rows fresh spec Tx I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya6 s hp hp item r(proj1(proj1 Group item In))(proj1 Tr));congruence).
subst item;intros b len a Seg Cell.
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len Group In Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;apply Keep;lia. }
destruct(Ybg t tx tx_rows fs spec Tt I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya6 t stop hp item r(proj1(proj1 Gt item In))(proj1 Mid));congruence).
subst item;exact(conj(proj1(proj1 Gt r In))(proj2 Mid)). }
split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.

Lemma YePG(s t e f:state 64 F)tab key rv:
RM s ->RM t ->mapped s ->Yl e=Yl s ->Yl t=Yl f ->
Yc1b s bs tx tab ->Ya e(strlit "t")tab ->Ya e(strlit "key")key ->
Ya e(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,e)=(Some(panSem.Return rv),f) ->
YaI5 s t.
Proof.
intros R T M E Z Slot Tab K V Run;split;[exact T|intros O L].
destruct(paid_frame s e R E)as(Re & A);destruct(A O L)as(W & Oe & Le).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite E;exact M).
assert(SlotE:Yc1b e bs tx tab)by(change(Yc1b(Yl e)bs tx tab);rewrite E;exact Slot).
destruct(YgAx e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Re Oe Le SlotE Me Tab K V Run)as(U & _ & Rest).
exact(YaCS s f t tx msg(conj(eq_trans U W)Rest)
(f_equal(@Yx F)Z)(f_equal(@memaddrs 64 F)Z)(f_equal(@be 64 F)Z)).
Qed.
Lemma YgzY phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YaI5 s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
split;[|exact K].
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(Ybg s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)key(proj1 M)TG Slot A Run)
as(en & fin & ret & Tab & Key & V & Entry & Body & Exit).
exact(YePG s t en fin _ _ _ R T M Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
Qed.

Lemma YePi(s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaI5 s t.
Proof.
intros R T M Run.
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & Tab & K & V & Body).
exact(YePG s t en fin _ _ _ R T M Entry Exit(or_introl(proj2 Slot))Tab K V Body).
Qed.
End Effects.
End QaBH.

Module QaJg.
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
Import QdV QaB QaBH Qcp Qas QRr Qg6 QKg Qip Qac.
Import Qi7 QbeD QaBn Quw Qeu QT QU Qan Qp7 Qaj QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa Qbf QaG QKO QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@YaI5 F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@paid_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@paid_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma Yj2s(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(YePi bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YgAd(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(YgzY bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgzY bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yj2s marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem Yd7F input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YaI5 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(YaI5 bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_frame bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(Ycu0 bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgAd bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(YhW s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ycu0 bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QaJg.

Module QaAo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 Qbe Qaa3 QDj QPb QLW QPW QWK Qxl QT Qa2 Qnv Qel QcK Qap QbV QhE Qbr Qp1 QxX QQ QjR QeV Qer QgR Qab Qao QJ Qbv Qag QbA Qj6 QkZ QN QBl Qk5 Qam.
Import QY QpV Qet QbQ Qaw Qh1 QZ.
Import Qma.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Lemma YahM stmt(e:state 64 F)site f args:
mapped e ->(f=strlit "charge_gas" \/f=strlit "stack_pop") ->YJ site f args ->
YcC stmt e Q site f args.
Proof.
intros M Kind Here x p ls rt r z At((Reg & Cell) & Px)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Cell)))as Ev.
assert(Check:YcE f=true)by(destruct Kind as[->| ->];reflexivity).
assert(Heap:Yk5 x z).
{ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct Kind as[->| ->].
- split;[|exact(conj D(conj B(Ydme x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Fr Enter Run)))].
destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
apply fmap_eq_flookup;intro k;exact(Ybw k 5(strlit "charge_gas")ltac:(vm_compute;reflexivity)
vs p ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- destruct(YZU x ev(strlit "stack_pop")args 1 p ls rt r z eq_refl Mx Fr Ev Enter Run Flow)as(G & W).
refine(conj G(conj D(conj B _)));intros q Low;apply W;split.
+ apply Ypy;[exact Fr|lia|lia].
+ pose proof(proj1 Fr)as L;change(scratchStart<=w2n ev)in L;lia. }
assert(Plain:Ypn x z ev).
{ split;[exact Heap|split].
2:{ destruct Kind as[->| ->].
- exact(Ylev x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Enter Run).
- destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(YgD0(set_locals ls(dec_clock x))z ev r Mx Ev Fr Run Flow). }
intros i I.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall j,j<280 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Cls:Yls ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ba:Ytw x ev(ev+n2w i)%w).
{ pose proof(proj1(proj1 Cell))as(_ & _ & _ & b & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _).
intros base c Hb Hc;rewrite B in Hb;rewrite C in Hc;injection Hb as <-;injection Hc as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YBk stmt e ev rec(ev+n2w i)%w(Yj x ev i)M Fr Gap Cls site f args Check Here x p ls rt r z At(conj(proj1 Cell)(conj Ba eq_refl))Enter Run Flow))). }
exact(conj(conj(YTG o x z _ _ _ _ _ Heap Reg)
(YBk stmt e ev rec a _ M Fr Gap(proj1 Clear)site f args Check Here x p ls rt r z At Cell Enter Run Flow))
(Move x z Plain Px)).
Qed.

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Theorem YfCC(e y:state 64 F)stmt bnd extra special r:
Yj7 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Live site f args) ->
(forall q,special q=true ->YqI q=false ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z) ->
YdX stmt e Live q) ->
Live e ->evaluate(stmt,e)=(r,y) ->YaU r ->Live y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(Yzp _ e Live T _(Yoq _ _ Live T bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Live f Rd T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
2:{ exact(Writers site f args(or_intror Ext)Here x p ls rt r0 z At Ix Enter Body Fl). }
clear B;rename Base into B.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(YahM _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
* exact(YahM _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(W & Step).
exact(conj W(Move x z Step Px)).
+ exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct(YqI q)eqn:Store.
2:{ exact(Special q Sp Store T x r0 z At Ix Body Fl). }
clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YarP x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem YfCD(e y:state 64 F)stmt bnd extra r:
Yj7 YqI(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->Yx1 f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(Ydv YhZ f=true \/extra f=true) ->YJ site f args ->
YcC stmt e Live site f args) ->
Live e ->evaluate(stmt,e)=(r,y) ->YaU r ->Live y.
Proof.
intros Check Class M Writers.
refine(YfCC e y stmt bnd extra YqI r Check Class M Writers _).
intros q Yes No;congruence.
Qed.

Theorem YcBg(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
YcC(YdN(Yh f0))e Live site f args) ->
Live e ->evaluate(YdN(Yh f0),e)=(r,y) ->YaU r ->Live y.
Proof.
intros Kind M Writers.
refine(YfCD e y _ Yx1(fun _=>false)r _(fun f B=>or_introl B)M _).
- destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)].
- intros site f args[W|Bad]Here;[exact(Writers site f args W Here)|discriminate].
Qed.
End Prefix.
End QaAo.

Module QaDU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QWK QaAo Qxq Qxl QT Qel QZ Qap QbV Qbu QbQ QTs QFp Qbr Qp1 QatO QQ QjR Qer Qab Q3J Qao Qbv QN Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).

Lemma Yby2 stmt(e:state 64 F)site args:
mapped e ->YJ site(strlit "charge_state_gas")args ->
YcC stmt e Live site(strlit "charge_state_gas")args.
Proof.
intros M Here x p ls rt r z At Ix En Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((Reg & Cell) & Px) & Bf & Ga).
pose proof(proj1(proj1(proj1 Cell)))as Ev.
pose proof(Ybcs stmt e x ev rec site args M Fr Gap Here x p ls rt r z At
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))En Run Flow)as(_ & Buf).
split;[|exact Buf].
pose proof En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & W).
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r(proj1 Mx)Ev A K W charge_cw Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
enough(Watch z /\Ypn x z ev)as(Wz & Step)by exact(conj Wz(Move x z Step Px)).
refine(Ye67 o bs tx msg fence first ev rec a Fr Gap x z
(YaF8(set_locals ls(dec_clock x))z r(proj1 Mx)Run)D B _ _(conj Reg Cell)).
- pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q H;apply Keep;intros i I E;subst q.
destruct H as[L|[L|(j & J & Eq)]].
+ rewrite Off in L by(cbn in I;intuition lia);lia.
+ rewrite Off in L by(cbn in I;intuition lia);cbn in I;intuition lia.
+ apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
- apply Keep;intros i I;apply(proj1 Hand);cbn in I|-*;tauto.
Qed.

Definition YcnM(f:mlstring):=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas").
Theorem YcnO(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
YcC(before_mark YbU(Yh f0))e Live site f args) ->
Live e ->evaluate(before_mark YbU(Yh f0),e)=(r,y) ->YaU r ->Live y.
Proof.
intros Kind M Writers.
assert(Check:exists bnd,Yj7 YqI(effect_function bnd 5)(before_mark YbU(Yh f0))=true /\
forall f,bnd f=true ->YRE f=true).
{ destruct Kind as[->| ->].
- exists YRE;split;[exact call_prefix_checked|auto].
- exists cc_bnd;split;[exact cc_prefix_checked|intros f B;unfold YRE;rewrite B;reflexivity]. }
destruct Check as(bnd & Check & Inc).
refine(YfCD o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ bnd YcnM r Check _ M _).
- intros f B;apply Inc in B;unfold YRE,cc_bnd in B;unfold YcnM;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args[Wr|Ext]Here;[exact(Writers site f args(or_introl Wr)Here)|].
unfold YcnM in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+ exact(Writers site f args(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+ exact(Writers site f args(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+ apply bool_decide_spec in C;subst f;exact(Yby2 _ e site args M Here).
Qed.
End Prefix.
End QaDU.

Module Qart.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QLW Q1l QL4 Qel Qfq QeJ QZ Qf7 QhE QbS Qbp QqM Qt3 QN Qk5 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.


Lemma YDs {F}(a:state 64 F)root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->w2n hp<=scratchStart ->
forall x,YdW a ev x ->scratchStart<=w2n x ->
Yls ev rec x /\Yen ev rec x /\YKO ev x /\
w2n rec<=w2n x /\cellP a ev rec x(memory a x).
Proof.
intros N Live Hp LimitHp.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(Ycz a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
intros x A High.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[X|X];[lia|].
pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(conj Cls(conj Hd(conj _(conj _(conj Sx(conj(Ba x Bm)eq_refl)))))).
- split.
+ exact(proj2 Cls 16 ltac:(cbn;tauto)).
+ destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
- destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
Qed.
End Qart.

Module Qbcd.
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
Import Qks QY Qn9 QU Qqs Qv6 QZ Qap Qak Qr5 Qid QJ Qac QN QaX Qj3 Ql4 Qav.
Open Scope N_scope.
Import extra.
Import panLang.
Local Opaque evaluate Yi.
Lemma YkFv {F}(s:state 64 F)msg w:
Ya s(strlit "msg")msg ->eval s(fst(fst Yw8))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
exists d,Yj s msg 128=panSem.Word d /\1024<=w2n d.
Proof.
intros M E N0.
assert(Nz:w<>n2w 0)by(intros ->;discriminate N0).
change(eval s(Cmp Lower(Const(n2w 1024))(Op Add[YenZ(strlit "msg");Const(n2w 1)]))=Some(ValWord w))in E.
destruct(Qr5.lower_true _ _ _ _ E Nz)as(a & b & [= <-] & R & Lt).
change(1024<w2n b)in Lt.
cbn[eval OPT_MMAP]in R.
destruct(eval s(YenZ(strlit "msg")))as[[[d]| |]|]eqn:Read;try discriminate R.
exists d;split;[exact(Ym5 _ _ _ _(QU.Ybc s _ _ _ M)Read)|].
change(Some(ValWord(d+(n2w 1+n2w 0))%w)=Some(ValWord b))in R.
injection R as <-;rewrite(proj1 WORD_ADD_0)in Lt.
destruct(N.lt_ge_cases(w2n d)1024)as[Small|Big];[|lia].
rewrite Yq in Lt by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition YbNY {F}(s t:state 64 F)ev flag:=
flag=ValWord(n2w 0) /\exists u last msg d,reached Ybm s YOy u /\
evaluate(YOy,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last /\globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a) /\
Yj u ev 112=panSem.Word msg /\Yj u msg 128=panSem.Word d /\1024<=w2n d.

Theorem YaoH {F}(s t:state 64 F)ev empty flag:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
YbNY s t ev flag.
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydl _ _ _ _ _(YlT YDS eq_refl)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(YeEp _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YcOb _ _ _ Guard)|].
unfold YTe in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst Yw8)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Key:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YkFv u msg w Key Test On)as(d & ReadD & Limit).
assert(Ey:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
pose proof(Ym5 _ _ _ _(Ydy y _ _ 112 Ey)V)as M.
exists u,last,msg,d;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst Yw8))YOy panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G(conj Foot(conj M(conj ReadD Limit))))]].
Qed.
End Qbcd.

Module QaEf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPb QPW QaB Qaa3 QDj Qart Qbcd QL4 QFK QY QT Qa2 Qqs QeJ QcK QZ Qap QaJ QaF QbV Qf7 Qak Qbg QCD QWz Qaim QhE QpV QQ QbS QgR Qqk QqM Qab Qbq QJ Qac Qag Qae0 QkZ QN Qj3 Qad Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykc h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Away:forall i,List.In i Yjf ->a<>(ev+n2w i)%w).

Lemma Ybmx(s t:state 64 F):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i Yjf ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
W s -> W t.
Proof.
intros G D B Keep((R & X & Apart & Old) & Path).
split.
2:{ refine(refund_trans initial s t Path(refund_memory s t(conj G(conj D(conj B _))))).
intros x Low;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia]. }
split.
- refine(YTG h s t _ _ _ _ _(conj G(conj D(conj B _)))R).
intros x Low;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia].
- split;[exact(proj1(Yawz s t s ev rec Fr Gap G Keep(conj X(fun _ _=>eq_refl))))|split].
+ assert(K:forall j,List.In j[8;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c L8 L232;rewrite K in L8,L232 by(cbn;auto);exact(Apart b c L8 L232).
+ rewrite(Keep a Away);exact Old.
Qed.

Lemma YcdH(s t:state 64 F)dst val:
YuS Yjf dst val=true ->W s ->evaluate(panLang.Store dst val,s)=(None,t) ->W t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Ybmx s t(proj2(Ybi _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(YbE _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma Yd4P(s t:state 64 F):
mapped s ->W s ->evaluate(Yo2,s)=(None,t) ->W t.
Proof.
intros M Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3)(Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Ybmx s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Free;apply Other;apply Free;cbn[Yjf List.In];auto 8.
Qed.

Lemma watch_move(s t:state 64 F):Yl t=Yl s ->W s ->W t.
Proof.
intros E(C & Path);exact(conj(watch_frame h s t _ _ _ _ _ _ _ _ E C)(refund_trans _ _ _ Path(YAR _ _ E))).
Qed.

Theorem YgRC(s t:state 64 F)flag:
mapped s ->W s ->YbNY s t ev flag ->W t.
Proof.
intros M W0(_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:W x).
{ apply(Ybmx s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ Site)| |exact W0].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Yjf List.In]in *;tauto. }
refine(watch_move last t End _).
rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(YaB Yo2 _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(YcdH x u(Yfl(strlit "ev")64)(Op asm.Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YcdH u v(Yfl(strlit "ev")72)(Op asm.Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A Mx))as Mv.
destruct(Yd4P v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w last Path _).
exact(refund_stack _ w last ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr
(proj1(proj1(proj2 Qw)))Push Logic.I). }
exact(watch_stack YHU h w last ev rec 2 _ bs tx msg fence first a reject_push_effect
(YP _ _ _ _ Cond Mv)Fr Gap Clear Push Logic.I Qw).
Qed.
Lemma YkFi(en mid post fin y:state 64 F)flag value:
mapped en ->W en ->YbNY en mid ev flag ->
Yl post=Yl mid ->mapped post ->
evaluate(QCD.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->W y.
Proof.
intros M Q Depth Fp Mp Tail Fy.
refine(watch_move fin y Fy _).
destruct(watch_move mid post Fp(YgRC en mid flag M Q Depth))as(Qp & Path).
split.
2:{ refine(refund_trans initial post fin Path _).
exact(refund_stack _ post fin ev rec 1 _ started_tail_checked Mp Fr(proj1(proj1(proj2 Qp)))Tail Logic.I). }
exact(watch_stack _ h post fin ev rec 1 _ bs tx msg fence first a started_tail_checked Mp Fr Gap Clear Tail Logic.I
Qp).
Qed.
End Rejection.

Lemma Y4g {F}(s:state 64 F)root stack ev rec tail l hp a:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
YdW s ev a ->scratchStart<=w2n a ->
Yel ev rec a /\(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) /\
cellP s ev rec a(memory s a).
Proof.
intros N Live Hp Limit Own High.
destruct(YDs s root stack ev rec tail l hp N Live Hp Limit a Own High)as(C & _ & O & R & P).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(YxU s ev rec hp a(Yev s ev rec(proj1(proj1(proj2 Live))))Fe Hp Own)as[X|X];[lia|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Apart:forall i,i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i I D E Eq;apply(f_equal(@w2n 64))in Eq;destruct X as[X|[->| ->]];rewrite !Off in Eq by lia;lia. }
split;[exact(conj C(conj O(conj R(conj(Apart 32 ltac:(lia)ltac:(lia)ltac:(lia))(Apart 40 ltac:(lia)ltac:(lia)ltac:(lia))))))|].
split;[|exact P];intros i I;apply Apart;cbn[Yjf List.In]in I;intuition lia.
Qed.

Definition Yrj {F}(pre y:state 64 F)ev:Prop:=
forall origin bs tx msg fence first rec a,YG ev ->w2n rec+104<=w2n ev ->
Yel ev rec a ->(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->
Ykc origin pre bs tx msg fence first ev rec a ->Ykc origin y bs tx msg fence first ev rec a /\refund_path pre y.

Lemma YaY2 {F}(h pre en mid post fin y:state 64 F)f ev flag value:
mapped h ->evaluate(YdN(Yh f),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f)h Ybm en ->
YbNY en mid ev flag ->Yl post=Yl mid ->mapped post ->
evaluate(QCD.after_started,post)=(Some(panSem.Return value),fin) ->
Yl y=Yl fin ->Yrj pre y ev.
Proof.
intros M Run Eq R Depth Fp Mp Tail Fy o bs tx msg fence first rec a Fr Gap Clear Away(Regions & Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YkFi o pre bs tx msg fence first ev rec a Fr Gap Clear Away en mid post fin y flag value Me _ Depth Fp Mp Tail Fy).
assert(Heap:Yk5 pre en).
2:{ exact(conj(conj(YTG o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity.
Qed.
End QaEf.

Module QaAU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB QDj Qas Qp7 QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition setup_data(x:S):Prop:=
(forall L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition YvF ev rec a(x:S):=
Ykc s x bs tx msg fence first ev rec a /\setup_data x.
End Loss.
End QaAU.

Module QaZ6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkl QdN Qkh Qig Q3j QaiZ QDj QaAU QCE Qom Qas QY Qah QhS QZ Qap QbQ Qxp QaD QaV QQ QjM Qv3 Qao QJ QN QdO QG Qad Qam Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.




Lemma YVc(start x t o:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec addr ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yjt x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->
YvF o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x ->
Yjt t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev /\
YvF o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After(aa & ak & Linked) ((R & Sx & Bank & Cell) & Rows0 & Cache).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 \/ i=168 \/ i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split.
{ exists aa,ak;refine(Yx2 x t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked K Dom Be _ _).
- intros loc Bound;apply Low;change(w2n Yy)with scratchStart;lia.
- intros;apply B;tauto. }
destruct Clear as(_ & _ & Rx & N32 & N40).
split.
2:{ split.
- intros items Input;pose proof(Rows0 items Input)as Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 x t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Rows _ _ Before After).
+ constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
* unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
* intros loc End;apply Low;exact(N.le_trans _ _ _ End Max).
+ intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed & Ok).
exact(Yao key Ya34 Closed(YcX,u) (proj1 M)Ok _ t Body).
- intros ws item kb Input.
refine(Yxj ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x t K _ Dom Be _(Cache ws item kb Input)).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (YcX,u) (proj1 M)eq_refl _ _ Body).
+ intros loc Bound;apply Low;change(w2n Yy)with scratchStart;lia. }
split.
- refine(YpL o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(YsX x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
End QaZ6.

Module QbOI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanJ QT Qpd QU Qap QQ QjR QWx QEI Qamd Qab ReachKey Qao QJ QkZ QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YbkX {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->YG ev ->
YfD e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(YdN(Yh(Yi7 op)))e site x ->YJ site(strlit "warm_address")args ->
wmark(Ygx op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 site _ args Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(YbO0(wmark(Ygx op))(wax op)(wlf op)wal(Ygx op)(Yn0 op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)(warm_closed op Op)(Yn0 op)(warm_check op Op)
z site x(proj1 Mz)(reached_root _ _)I(Kz(cut_scanned op Op))Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YbaV in Mk;subst site;destruct Here as(_ & <-).
exact(Y4K x _ _ _ _ _ Mx Key Enter).
Qed.
End QbOI.

Module Qcak.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qci QjN QkI Qqi QT Qkw QU Qqs QAx Qsy QQ QtS QeV Qat Qri QanE Qab Qjn QJ Qag Qa8 QN Qj3 QRJ QnL Qaw.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Lemma YcDH {F}(s t:state 64 F) (rec:word 64)err:
mapped s ->Y7 s ->child_arena s rec ->
evaluate(snd Yw8,s)=(Some(Exception evm_tag err),t) ->
(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a<scratchStart \/w2n rec<=w2n a ->memory t a=memory s a).
Proof.
intros M Ga Ar Run.
destruct(YCt _ _ _ QAx.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only s t _(proj1 M)Early)as Same.
split;intros;[now rewrite(f_equal snd Same:globals t=globals s)|now rewrite(f_equal fst Same:memory t=memory s)]. }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).

assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact(proj1 M)).
unfold QAx.child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
assert(Avoid:@Y7o F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YIp x vs p ls rt Look)as(-> & _).
exact(Yjh(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ya4j true _ _ _ _(strlit "cm")One(strlit "child_message")YaFH launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(YIp(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct Ar as(fp & sp & Fp & Sp & Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YOX(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m & -> & Lo & Hi & Gm).
destruct(YUk(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region & Rlo & Rhi & Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlG _ _ _ _ Launch);exact(proj1 M)).
pose proof(YcVR site fin m err Cs Cm Tail)as Same.
pose proof(eq_trans Exit End)as SF.
assert(Final:Yx t=Yx mid)by(exact(eq_trans(f_equal(@Yx F)SF)Same)).
split.
- intros k Ne;cbn[set_locals dec_clock set_clock globals]in Gm;rewrite(f_equal snd Final:globals t=globals mid),Gm,Gv,FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[contradiction Ne;exact(eq_sym E)|reflexivity].
- destruct Ga as(hp & f & p & (_ & Fp0 & _) & (_ & _ & Low & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
intros a A;rewrite(f_equal fst Final:memory t=memory mid),<-(f_equal fst MGv:memory v=memory s).
apply Outside;unfold YwE;lia.
Qed.
End Qcak.

Module QdtV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaa3 QDj QPb QPW QaEf QT Qqs Qv6 QbF Qap Qak Qbg QaE QWz Qaim QhE QQ QeV Qqk Qab QJ Qac Qag QkZ QN Qj3 Qajf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykc h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Away:forall i,List.In i Yjf ->a<>(ev+n2w i)%w).


Lemma YlK5(s t:state 64 F)err:
mapped s ->W s ->evaluate(YOy,s)=(Some(Exception evm_tag err),t) ->W t.
Proof.
intros M Wx Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t err(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t err(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w & Cond & Push).
pose proof(YcdH h initial bs tx msg fence first ev rec a Fr Gap Away s u
(Yfl(strlit "ev")64)(Op asm.Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YcdH h initial bs tx msg fence first ev rec a Fr Gap Away u v
(Yfl(strlit "ev")72)(Op asm.Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
destruct(Yd4P h initial bs tx msg fence first ev rec a Fr Gap Away v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w t Path _).
exact(refund_stack _ w t ev rec 2 _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr
(proj1(proj1(proj2 Qw)))Push eq_refl). }
exact(watch_stack YHU h w t ev rec 2 _ bs tx msg fence first a reject_push_effect
(YP _ _ _ _ Cond Mv)Fr Gap Clear Push eq_refl Qw).
Qed.
End Rejection.

Lemma YiVD {F}(h pre en mid t:state 64 F)f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f)h Ybm en ->
YD en ev ->Ybd en ->
evaluate(Ybm,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->
Yrj pre t ev \/
(exists u last,globals u=globals en /\Yrj pre u ev /\reached Ybm en(snd Yw8)u /\
evaluate(snd Yw8,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last).
Proof.
intros M Run Eq R Ev(empty & Empty)Throw Exit.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(Ybz9 en mid ev empty err(proj1 Me)Ev Empty Throw)
as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ Me At)as Mu.
assert(Heap:Yk5 pre en).
{ split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity. }
assert(Head:Yrj pre u ev).
{ intros o bs tx msg fence first rec a Fr Gap Cls Away(Regions & Cell).
refine(Ybmx o pre bs tx msg fence first ev rec a Fr Gap Away en u Gl _ _ _ _).
- now rewrite(proj2 Me),(proj2 Mu).
- exact(Qbg.reached_byte_order _ _ _ _ At).
- intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Yjf List.In]in *;tauto.
- exact(conj(conj(YTG o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
destruct Cases as[->| ->].
- left;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a last t(eq_trans Exit End)
(YlK5 o pre bs tx msg fence first ev rec a Fr Gap Cls Away u last err Mu
(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)Branch)).
- right;exists u,last;exact(conj Gl(conj Head(conj At(conj Branch(eq_trans Exit End))))).
Qed.
End QdtV.

Module Qa4m.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QPW QaEf Qcak QdtV QY QT Qkw QZ QbF QaE QpV QQ QeV Qv3 Qab QJ Qac Qag QkZ QN Qj3 Qad Qaw.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.

Theorem YhhI {F}(h pre en mid t:state 64 F)f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f)h Ybm en ->
YD en ev ->Ybd en ->Y7 en ->
evaluate(Ybm,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->Yrj pre t ev.
Proof.
intros M Run Eq R Ev Empty Ga Throw Exit.
destruct(YiVD h pre en mid t f prefix ev err M Run Eq R Ev Empty Throw Exit)
as[Done|(u & last & G & Head & At & Branch & End)];[exact Done|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M R)At)as Mu.
assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite G;exact Ga).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & Bank & Old) & Path).
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(YcDH u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(watch_move o pre bs tx msg fence first ev rec a last t End _).
split.
2:{ refine(refund_trans pre u last Path(refund_scratch _ _ _ _ Branch Keys _));intros;apply Words;lia. }
split.
- refine(YpL o u last _ _ _ _ _ Reg _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(YsX u last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by discriminate;exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;discriminate|apply Keys;discriminate|exact Dom|exact Be|].
intros loc Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- split;[exact(proj1(YdDO u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch))|split].
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros base cap L8 L232;unfold Yj in L8,L232;rewrite Words in L8,L232 by(right;rewrite Off by lia;lia).
exact(Bank base cap L8 L232).
+ rewrite Words;[exact Old|right;exact(proj1(proj2(proj2 Cls)))].
Qed.

Lemma YWC {F}(s:state 64 F)ev:Yrj s s ev.
Proof. intros o bs tx msg fence first rec a Fr Gap Cls Away Q;exact(conj Q(YAR s s eq_refl)). Qed.

Theorem Ybar {F}(h pre en mid t:state 64 F)f ev err:
mapped h ->evaluate(YdN(Yh f),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f)h Ybm en ->
YD en ev ->Ybd en ->Y7 en ->
evaluate(Ybm,en)=(Some(Exception evm_tag err),mid) ->
Yl t=Yl mid ->Yrj pre t ev.
Proof. exact(YhhI h pre en mid t f(YdN(Yh f))ev err). Qed.
End Qa4m.

Module QXH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbP Qiq QT Qah Qau Qax QTI Qce QdK QaE Qaj QQ Qai QcL Qf9 QJ Qag QkZ QNg QN QG Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Definition YbHs(p:prog 64):=match p with
|Dec k _(Var Global g) (Seq(Call _ f _)_) =>
bool_decide(k=strlit "empty") && bool_decide(g=strlit "evm_empty") && bool_decide(f=strlit "set_retdata")
|_=>false end.

Example generic_observer:YbHs Ybm=true.
Proof. reflexivity. Qed.
Example generic_closed:forallb(YaE YbHs YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_init:forallb(YaE YbHs Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YfWU f:=bool_decide(f=strlit "frame_mem_alloc" \/f=strlit "trap_with").
Example extra_closed:forallb(Qah.entry_ok scratch_key YfWU)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdC9 f:=YfWU f || Yaq9 f.
Lemma Yjqc {F} sp:@YtB(Yll sp)F YdC9.
Proof.
intros f Q;unfold YdC9 in Q;apply orb_true_iff in Q as[Pure|Ext];[|exact(YaVj sp f Ext)].
intros vs pc ls sh L s t v M S E.
destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold Yll in *;rewrite(Yao _ _ extra_closed(_,set_locals ls s)(proj1 M)(YbJG _ _ _ _ _ _ extra_closed Decl Pure)_ _ E);exact S.
Qed.

Definition YggE:=Ya35++List.map strlit
["stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";"u256_is_zero";"sat_word";"add_sat";"ceil32";"words_of";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"extend_memory_cost2";"htab_has";"is_warm_address";"charge_gas";"warm_address";"ext_code_of";"is_valid_delegation";"calculate_delegation_cost";"calculate_message_call_gas";"frame_mem_alloc";"extend_memory"].
Definition Yjpo:=Eval vm_compute in fold_left Yp4 YggE YdC9.
Definition YdC5 f:=arena_check Yjpo(YdN(Yh f)) &&
keeps_key(strlit "ev")Yme(YdN(Yh f)).
Lemma YjpN:YdC5 guestFn_op_staticcall=true /\YdC5 guestFn_op_delegatecall=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YvP input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Ybm en ->lower<=clock en ->Y7 en.
Proof.
intros D start U P R Time.
refine(YkX YbHs start en Ybm lower generic_closed generic_init
_ _ _ _ _ _(Yad guestAst _ s0 D)U P generic_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.

Lemma YaYg {F} f(h pre en:state 64 F)ev(rec:word 64):
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped h ->YD h ev ->
(exists sp,FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
evaluate(YdN(Yh f),h)=(None,pre) ->Yx pre=Yx en ->
Y7 en ->
exists fp sp,YD en ev /\FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n rec.
Proof.
intros K M Ev(sp & Sp & Side)E Data(hp & f1 & s1 & (_ & Fp1 & Sp1) & (_ & _ & _ & Bound & _)).
assert(Ok:YdC5 f=true)by(destruct K as[->| ->];apply YjpN).
unfold YdC5 in Ok;apply andb_true_iff in Ok as(A & B).
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)YggE YdC9(Yjqc sp))as Env.
assert(Keep:Yll sp(globals pre))by exact(Yp8 _(YSw sp)_ Env _ A h pre _ M Sp E Logic.I).
change(FLOOKUP(globals pre)(strlit "scratch_ptr")=Some(ValWord sp))in Keep.
rewrite(f_equal snd Data:globals pre=globals en),Sp1 in Keep;injection Keep as <-.
exists f1,s1;split;[|split;[exact Fp1|split;[exact Sp1|lia]]].
unfold YD;rewrite<-(f_equal snd Data:globals pre=globals en).
exact(eq_trans(Yao _ _(proj1 active_writer_table)(YdN(Yh f),h)(proj1 M)B _ _ E)Ev).
Qed.
End QXH.

Module QcZM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr Qa4m QaEf Q4k QCD QXH QatA Qbcd QbwE QT QU QaK Qap QaE Qgx QbK QaM QQ QbZ QjR Qbp Qab Qai QaH QoB QaaR QJ Qac Qag QkZ QiU Qaa QN QG Qay Qj3 QzG.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdOv(start s y:S)op(Fail:S->word 64->Prop):Prop:=
exists h f t,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f /\
(reached QG.entry_call start(Yh f)h /\reached Yz s(Yh f)h) /\
Yl h=Yl(YaY s(n2w op)) /\
((exists exn ev0,YD s ev0 /\evaluate(Yh f,h)=(Some(Exception(strlit "EvmErr")exn),t) /\
((evaluate(YdN(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t ev0) \/
exists pre en mid,evaluate(YdN(Yh f),h)=(None,pre) /\Yx pre=Yx en /\
reached(Yh f)h Ybm en /\YlW en /\
evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\Yl t=Yl mid /\
Yrj pre t ev0 /\Fail pre ev0) /\
exists z u,Yl z=Yl t /\evaluate(Yve,set_var(strlit "err")exn(set_locals(locals s)z))=(None,u) /\Yl y=Yl u) \/
(exists value en mid flag,evaluate(Yh f,h)=(Some(panSem.Return value),t) /\
Yl y=Yl t /\reached(Yh f)h Ybm en /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\YlW en /\
(exists ev pre,YD s ev /\YD en ev /\YbNY en mid ev flag /\
evaluate(YdN(Yh f),h)=(None,pre) /\Yx pre=Yx en /\
Yrj pre y ev /\Fail pre ev))).

Lemma Yknw input ctxt s0 k s u y op j ev rec lower(Fail:S->word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock u ->YD s ev ->YG ev ->w2n(rec:word 64)+104<=w2n ev ->
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
(op=244 \/op=250) ->reached QG.entry_call start Yz s ->mapped s ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
source_work YI Yz s=Some j ->Yl y=Yl u ->
YGE y ->(forall pre,Yrj pre y ev ->Fail pre ev) ->
(forall pre t z u exn,Yrj pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl y=Yl u ->Fail pre ev) ->YdOv start s y op Fail.
Proof.
intros D start U P Time Ev Fr Gap Scratch Op Root M Fetch Call W End Bad Loss Caught.
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
assert(B:exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yaz op)=Yh f)
by(destruct Op as[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto).
destruct B as(f & Kind & Fb).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(YbVj _ s _ z op rv Op Cen Hop DL Run)as(h & t & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(Yn _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|right]]]].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f))=fst(Yj9(YnY op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(Yafs op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
assert(F:Yl y=Yl t)by(rewrite End;exact HEnd).
exists value,en,mid,flag;split;[exact HRun|split;[exact F|split;[exact R|split;[exact E|split;[exact Q|]]]]].
pose proof(Yn _ _ _ _ _ _ AtH R)as Inside.
pose proof(Yn _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(YaYg f h pre en ev rec Kind Mh ltac:(unfold YD;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp & sp & A & Fp & Sp & Bound).
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
exists ev,pre;split;[exact Ev|split;[exact A|]].
assert(Depth:YbNY en mid ev flag).
2:{ split;[exact Depth|split;[exact Prefix|split;[exact Data|]]].
pose proof(YaY2 h pre en mid post fin y f ev flag value Mh Prefix Data R Depth Fp0 Mp Tail(eq_trans F Exit))as Rt;exact(conj Rt(Loss pre Rt)). }
apply(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E).
intro H;pose proof(One H)as Eq;rewrite H in E.
refine(YgIL input ctxt s0 k en mid ev rec[]D ReachG
A Ga(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Bound)))) (conj Fr(conj Gap _)) (or_introl Q)E(Ybh1 y mid _ Bad)).
+ intros a I;inversion I.
+ exact(f_equal(@Yx _)(eq_trans F Eq)).
- destruct(YbDw _ s _ z op exn Op Cen Hop DL Run)as(h & t & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(Yn _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|left]]]].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:forall pre,Yrj pre t ev ->Fail pre ev).
{ intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt
(YP _ _ _ _ HRun Mh)HEnd eq_refl Handler End). }
exists exn,ev;split;[exact Ev|split;[exact HRun|split;[|exists z,u;exact(conj HEnd(conj Handler End))]]].
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target Yhe[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(Yacn op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ left;exact(conj Early(Lost t(YWC t ev))).
+ right;exists pre,en,mid;refine(conj Prefix(conj Data(conj R(conj Q(conj E(conj F _)))))).
pose proof(Yn _ _ _ _ _ _ AtH R)as Inside.
pose proof(Yn _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(YaYg f h pre en ev rec Kind Mh ltac:(unfold YD;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp & sp & A & _).
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
pose proof(Ybar h pre en mid t f ev exn Mh Prefix Data R A(ex_intro _ empty Empty)Ga E F)as Rt.
exact(conj Rt(Lost pre Rt)).
Qed.

 
Lemma Yknx start s y op Fail:
YdOv start s y op Fail ->
exists h f ev pre r,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f /\
(reached QG.entry_call start(Yh f)h /\reached Yz s(Yh f)h) /\
Yl h=Yl(YaY s(n2w op)) /\YD s ev /\
evaluate(YdN(Yh f),h)=(r,pre) /\YaU r /\Fail pre ev.
Proof.
intros(h & f & t & Kind & Fn & Hit & Eq & Cases).
destruct Cases as[(exn & ev & E & _ & [(Early & Bad)|(pre & en & mid & Prefix & _ & _ & _ & _ & _ & _ & Bad)] & _)|
(v & en & mid & flag & _ & _ & _ & _ & _ & ev & pre & E & _ & _ & Prefix & _ & _ & Bad)].
- exists h,f,ev,t,(Some(Exception(strlit "EvmErr")exn)).
exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Early(conj eq_refl Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
Qed.
End QcZM.

Module QaDB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QY QoU QZ Qap Qf7 Qbp QqM QeX QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.


Import ListNotations.

Lemma Y6a {F}(a out:state 64 F)ev rec:
YG ev ->Ycp a ev rec ->
(forall x,YdW a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,YcJ out ev b len ->YcJ a ev b len.
Proof.
intros(Pf & Roof & _)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(q & c & P & D & Z & Rest)].
- left;refine(YAS a out ev tab b len Name _ _ Del).
+ apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
+ intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;unfold Yj in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yj in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exists v,c;exact(conj Slot(conj D(conj Z Rest))).
Qed.
End QaDB.

Module QaIP.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QjB QDj Qa05 QaDB Qf3 Q1H QaUz QPW QaEf Qvg Qas QeJ Qp7 QatP QoU QZ Qap QaE QaD QhE QbS Qbp QqM QeX QaR QN Qart Qel QWz.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition YBW:Prop:=
(forall rec a,YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
Yen ev rec a ->cellP s ev rec a(memory s a) ->Ykc s pre bs tx msg fence first ev rec a) /\
(forall L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB pre ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition YcuN(t:state 64 F):Prop:=
forall rec a,YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->Yen ev rec a ->
Ykc s pre bs tx msg fence first ev rec a ->
YeG s t bs tx msg fence first /\memory t a=memory s a /\YD t ev /\
(forall L,Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,YbB pre ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YdNP start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YcuN t ->YBW ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity)Tail(Watch & Preserve & CacheStep).
pose proof(proj1(proj1 X))as(E & R & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
YeG s t bs tx msg fence first /\memory t x=memory s x /\YD t ev /\
(forall L,Ybs pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,YbB pre w q k bs pl rows n bo arr tx log builder msg fence first ->
YbB t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand(Watch rec x Fr Gap Cls Hand Cell)). }
assert(Header:YdW s ev(ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(Y6a s t ev rec Fr Full(fun x A H=>proj1(proj2(Keep x A H))))as Stable.
pose proof(CacheEnd ws item kb(CacheStep ws item kb Prefix))as Ct.
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full(fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Row items(Preserve items Rows)).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
Lemma YkFm start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yrj pre t ev ->YBW ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Live Head Tail.
refine(YdNP start t root stack rec tail l kb Before After N X C Live Head _).
intros r a Fr Gap Cls Away Hand Watch.
destruct(Tail s bs tx msg fence first r a Fr Gap Cls Away Watch)
as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
- intro L;exact(YFZ pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
- intros ws item key;exact(YFY pre t ws item key bs pl rows n bo arr tx log builder msg fence first Path).
Qed.
End Prefix.
End QaIP.

Module QcGX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 Qbe Qh1 QjY QPb QLW Qas QHj QT QU Qke QZ QbQ QaV Qp1 QSV QxX QZq QQ QWY QbS Qbca QQy Qgf Qab QhY QiY Qrq Qd9 QJ Qac Qag Qj6 QN Qet QB3 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Definition YaaU {F}(s t:state 64 F)ev:=
forall a,YKO ev a ->memory t a=memory s a.

Lemma Ycf1 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(YaaU s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last v,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(YaaU s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _[]q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:YcE(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(YaKc body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(YjI body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YW9 s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YaaU s z ev).
{ exact(proj2(YZU s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YEh Look)as Eb;subst bd.
pose proof(YNo(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]].
2:{ exact(Yej s t ev(eq_trans(f_equal(@Yx _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y2J o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YaXs s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YebH {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(YaaU s t ev /\Yk5 s t) /\(Yab s ev ->Yab t ev) \/
exists u last w,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(YaaU s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y2J o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YdPP s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YaaU s z ev).
{ refine(reader_invocation body start(fun u=>YaaU s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(YfT o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YaaV s z t Ft Heap)]|]]].
2:{ destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
apply(Yej s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YbaZ _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(YAp s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz & Gz).
assert(Buf:Yab s ev ->Yab u ev).
{ apply(Yej s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yw5 s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YP6 _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YfT o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YebK {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u /\mapped u /\Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(YaaU s u ev /\Yk5 s u) /\(Yab s ev ->Yab u ev) /\Ya u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(YhH body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YW9 s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YaaU s z ev).
{ exact(proj2(YZU s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YmM 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(Ybhc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(Yi0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YbeX(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:Yw5 s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Yrh(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YV9 s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(YYa s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YP6 _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YaXs s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Ybsi s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yi0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QcGX.

Module QbGG.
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
Import Qi7 Qwh QjY Qas QT QU Qke Qa4g Qape Qan Qaj Qhk Qp1 QrT QQ QbZ Qa6 QbS Qbp Qab Qai QJ QeR QfY Qaa QaQ0 QaG QN QkW QG Qaz Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem YaVi input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(Yi0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y1a input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Ya8Z en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QbGG.

Module Qa1V.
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
Import Qi7 Qwh Qd6 QjY QcGX QbGG QLW QJt Qas QeL QY QT QU Qke Qm7 QsG QVG Qan QZ Qap Qcw Qaj Qm4 Qhk QaV QhE Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qbp Qer Qab Qai QJ QeR QfY Qag Qaa QN QkW QG Qk5 Qaz Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.




Lemma YaIN {F}(s t:state 64 F)ev rec x v:
YG ev ->YKO ev x ->cellP s ev rec x v ->YZn t ev rec ->
YaaU s t ev ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _)A(_ & Bank & E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/ i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.

Lemma YMg {F}(s t:state 64 F)ev rec x v:
YG ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->YZn t ev rec ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _)Gap A(_ & Bank & E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold Yj in B,C;rewrite W in B,C by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.

Theorem YaWV(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->Yah bs tx) ->
reached QG.entry_call start fb h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yls ev rec x ->YKO ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Ycf1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(YaIN h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yx _)F1)).
pose proof(YaIN h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YebK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yx _)F2)).
pose proof(YaIN u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YebH _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(YaIN u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yx _)F3)).
pose proof(YaIN u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YZZ chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(YZZ chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(YebM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YMg u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YdiK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(YMg en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(YZZ T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(YMg en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y1a input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(YZZ T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
End Qa1V.

Module Qbrr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qd6 Qbe Qa1V Qxu QEj QaIr QaA7 Qbh4 QaDt Qbgc QahW Qaqw QaQ7 QT Qa2 Qfq FirstDirectRows Qt5 Qap QFC Qij QaV QhE Qnf QdN QQ Qa6 QEi QeV QhJ Qd7 Qao QJ Qis QN Qa3 Qk5 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma YaoA {F}(x z:state 64 F)ev rec a val0:
YG ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->cellP x ev rec a val0 ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall loc,w2n rec<=w2n loc ->memory z loc=memory x loc) ->cellP z ev rec a val0.
Proof.
intros Fr Gap High W Keys Words.
exact(YMg x z ev rec a val0 Fr Gap High W
(YIs x z ev rec Fr Gap Keys Words(proj1 W))Words).
Qed.

Theorem YldR {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
YhM h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
Yls ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->
cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_ & _ & Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,YLG f=true ->YJ site f args ->
Yha(Yh guestFn_op_sload)h P site f args).
2:{ refine(YaAd(Yh guestFn_op_sload)h P
(fun x y H _ _=>cellP_data x y ev rec watch _ H)YLG Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG.
exact(YBk _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(YaoA x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _(Ycz x ev rec(proj1 W))A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
apply(YaoA x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _(Ycz x ev rec(proj1 W))A)))).
+ destruct(YbQh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
apply(YaoA x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros loc Hloc;exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body loc(N.le_trans _ _ _(Ycz x ev rec(proj1 W))Hloc)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YbQ2(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YaoA x z ev rec watch _ Fr Gap High W).
-- exact(YbM9(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YbzI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(Ycz x ev rec(proj1 W))
(YbwU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(Ycz x ev rec(proj1 W))H)Body).
Qed.
End Qbrr.

Module QdtW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB Qkh QlV QJf QaAU Qbrr QCE Qbge QaCK Qas QY QT QX0 Qpd QU QE7 Qfq QcK Qap QaD QQ Qgr QOR Qbq Qac QtZ QbA Q9n Qbs QxQ QaR QN Qar Ql2 QaO QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.

Import ListNotations.
Section Warm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(o:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YvF o bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ylai(s t:S)ev rec a addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->mapped s ->
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Ywu s(Y8(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Live ev rec a s ->Live ev rec a t.
Proof.
intros Fr Gap Above M Setup RelKey Addr Run Before After((R & Cell) & Rows0 & Cache).
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:Yj s ev 168=Word(Yv r))by(rewrite Pa;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv r))by(rewrite Pa,A;apply Ybo).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(Yhs s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
split;[split|split].
- refine(YpL o s t bs tx msg fence first R _).
intros owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(YgR fin t bs tx msg fence first O Ft).
exact(proj1(YbA3 en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men
(YgR s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)).
- pose proof(proj1(Yoy en fin hp rv Men H Al Lim SetCall))as Keys.
pose proof(Ycz s ev rec(proj1 Cell))as Low.
refine(YaoA s t ev rec a _ Fr Gap Above Cell _ _).
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);apply Keys;cbn in I|-*;tauto.
+ intros loc Bound;rewrite(f_equal memory Ft:memory t=memory fin).
exact(YJ9 en fin hp r addr(n2w 1)rv(proj1 RowEn)H Lim Men eq_refl eq_refl eq_refl SetCall loc
ltac:(change(w2n Yy)with scratchStart;lia)).
- intros L0 I.
apply(YcK fin t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After Ft).
exact(Yd4K en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 r hp addr(n2w 1)rv Men After
(YcK s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After eq_refl(Rows0 L0 I))
(or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall).
- intros ws item kb I.
refine(YcD fin t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft _).
exact(YbDt en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
(YcD s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(Cache ws item kb I))
(or_introl eq_refl)S152 RowEn H Al Lim Rel M eq_refl eq_refl eq_refl SetCall).
Qed.
End Warm.
End QdtW.

Module QauI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QXl Qax QQ Qamd Qao QJ QkZ QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Definition YcEF op q :=
wcall q && negb(wmark(Ygx op)q || wmark(strlit "code_address")q).

Lemma Yfid op:(op=244 \/op=250) ->
forallb(YaE(YcEF op)wcx)(functions guestAst)=true /\
excludes_site(YcEF op)wcx(YdN(Yh(Yi7 op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem YaQ3 {F} op(e x:state 64 F)site args:
(op=244 \/op=250) ->mapped e ->
reached(YdN(Yh(Yi7 op)))e site x ->YJ site(strlit "warm_address")args ->
wmark(Ygx op)site=false ->
site=delegated_warm /\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(Yfid op Op)as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YcEF in E;rewrite(Y60 _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply YbaV in Hit;subst site;destruct Here as(_ & <-);split;reflexivity.
Qed.
End QauI.
