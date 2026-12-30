From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0043 ProofBatch0063 ProofBatch0116 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0027 ProofBatch0028 ProofBatch0061 ProofBatch0128 ProofBatch0012 ProofBatch0030 ProofBatch0003 ProofBatch0007 ProofBatch0020 ProofBatch0070 ProofBatch0069 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0058 ProofBatch0071 ProofBatch0073 ProofBatch0057 ProofBatch0041 ProofBatch0062 ProofBatch0025 ProofBatch0019 ProofBatch0008 ProofBatch0011 ProofBatch0118 ProofBatch0103 ProofBatch0111 ProofBatch0067 ProofBatch0089 ProofBatch0084 ProofBatch0065 ProofBatch0125 ProofBatch0120 ProofBatch0080 ProofBatch0076 ProofBatch0077 ProofBatch0072 ProofBatch0124 ProofBatch0068 ProofBatch0087 ProofBatch0114 ProofBatch0079 ProofBatch0078 ProofBatch0102 ProofBatch0066 ProofBatch0126 ProofBatch0082 ProofBatch0083 ProofBatch0094 ProofBatch0127 ProofBatch0092 ProofBatch0123 ProofBatch0121 ProofBatch0090 ProofBatch0105 ProofBatch0112 ProofBatch0095 ProofBatch0010 ProofBatch0093 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0075 ProofBatch0104 ProofBatch0060 ProofBatch0097 ProofBatch0091 ProofBatch0108 ProofBatch0088 ProofBatch0086 ProofBatch0100 ProofBatch0081 ProofBatch0109 ProofBatch0101 ProofBatch0106 ProofBatch0099 ProofBatch0098 ProofBatch0113 ProofBatch0122 ProofBatch0096.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module QdHh.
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
Import Qcg3 QbnI.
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
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
 
Theorem Yipa input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 112)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 32=Yj gate msg 32 /\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 32)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+32)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YcmY en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Ydrb input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YckJ en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QdHh.

Module QdHi.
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
Import QbW2 QbnI QdHh.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qcg3.
 
Theorem Yltb input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
Yf0 en(child+n2w 112)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended msg 32=Yj en msg 32.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Ybd3 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yipa input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Recipient & _).
change(Yj(Yl ended)msg 32=Yj en msg 32);rewrite Final,Exit,Z;change(Yj z msg 32=Yj en msg 32);rewrite Recipient;unfold Yj;apply Obs;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdHi.

Module QdHj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbT Qcp QCy QY QT Qah Qb1 Qkj QU QaoK QaU8 QawZ QPB QVo QYN Qm7 QaYF Qy7 Qau QbC QaJ9 Qce Qayj Q57 QaZN Qan QZ Qap Qaj QaI QQ QLe QEH Qa6 Qab Qai Qbq Qjn QfU Qaf QJ QaW Qac QKy Qaa QN Qaq QiN QG QMt Qad Qbm Qae.
Import QclX QbnI.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
 
Theorem Yi5m input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
(j=168 \/j=176) ->Yf0 en(child+n2w j)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg(j-16)=Yj gate msg(j-16) /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:YVk j /\ j<>64 /\ j<>184)by(destruct J as[->| ->];unfold YVk;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(YaNR en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Ydrb input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YaNs en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.

Theorem Yi4T input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,en))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
(j=168 \/j=176) ->Yf0 en(child+n2w j)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended msg(j-16)=Yj en msg(j-16) /\Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Ybd3 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yi5m input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep & Held).
split.
{ change(Yj(Yl ended)msg(j-16)=Yj en msg(j-16));rewrite Final,Exit,Z.
change(Yj z msg(j-16)=Yj en msg(j-16));rewrite MsgKeep;unfold Yj;apply Obs.
left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QdHj.

Module Qccz.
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
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import Qap QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qcl Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qel QwQ QfF QbF Qwg QKj.
Import Qe0.
Import Qcd QeE Qjc Qim QmD Qakd Q8I.
Import Qakf Q7v.

Import Qdd.
Import QN QT QJ Qaf QaM Qd8 Qct QeZ QcG Qde Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA QeA Qbz QaZ Qae QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import Qau QY QU Qat Qak Qdo.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qaz Qfd.
Import Qa4.
Import QdD.
Import Q6T QuF QRY QMu QQg QRl Qdb.
Import Qaf0 Q9m Qwf QbJ Qbt QeM.
Import Q57.
Import QagG Qyu Qwd.
Import QFx QsJ QhJ Qa2 Qab.

Import Qce Qc8.

Import Qaci Qay QaH Qahg QdX Qahn Qah8.
Import QaeK Qadv.
Import Qas.
Import Qao Qcm.
Import QgJ.
Import QDX Qrx Qip.
Import Qaby QhV QpR Qa8.


Import Qb4.

Import QbC QaEx QU9 Qarl QAg Qawj.


Import QfY QbbW.


Import Q4a Q4J QVu Q2z Q4b.
Import QVo.
Import Qbej Qad Qy7.
Import QAY.
Import QZ QaA3.
Import Qbo0 QbmZ QtZ QgW Qcj QbA Qbg QcK Qbeg QD8 QaG QsA.
Import Qbo1 Qbo2 QaMg Qbo3 Qbo4.
Import Qa2R QaJ9.
Import Qa2S QaZN QaU8.
Import QaYF.
Import QC0 Qbb0.
Import Qbn Q9b QaA Qaq.
Import Qfp Qhy QbT.
Import Qb5 Qfv.
Import Qjx QfE Qcu QcA Qdw QfN QfW Qcs Qcp Qjk.
Import Qe2.
Import QfJ Qf4 QfL Qhg Qc9 QiA Qzl.
Import Qds QaF Qpn Qfu.
Import Qbs Qfw Qtc.
Import Qtl.
Import Qf0 Qx0 Qdy.
Import Qbd QWI QKr Qui.
Import QLH QjW.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import Q4A.

Import QEH.
Import QM5.
Import QabI QiN.

Import QPB Q3A Q1N.
Import QA0 Qage.

Import Qas8.
Import QbW Qar QcP Qgr QdV QlY Qbx Qbm.
Import Qadg.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qxw Qf8.
Import QfU QFs Qbq Qkj Qayj Q4B QawZ QaEW QaoK Qb1 Qap Qjn QYN QKy.
Import QlA QjZ QYs QaL Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT Qi5 QZb.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QbU QaE QZ0 Qcl Q4i Qiy Qm3 Qa1 QdW Qfc QdH QbK Qqv.
Import QTv Q4U.
Import QT8 QQk Qsi.
Import QUP.
Import QUX Q0v Qfe.
Import Qaau QbD QcZ.
Import QaX QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QsF QaY QnG Qbc Qdl.
Import Qabx QcD QhY Qbe.
Import QeQ QpO QkX Qhz.
Import Q7j.
Import QaTG.
Import Qbc4.
Import ffi.
Import Qun QBa QbV QfD QvX.
Import Qeq Qrd QwK Qca QaK Qek Qbp Qay QaC.
Import QH6 QiV.
Import QcW Qs4.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd.
Import Qa2 Qdu QHd QGL QgS.
Import QfF Qel Qjp.
Import Qcc QHG Qmo QbF.
Import QJ5 QAA QwQ QeO.
Import Qs9 Qq1.
Import QcR QrV Qeh Qbl.
Import Qbw Qbv QaV.
Import QcY Qv5 QDt Qok.
Import QkO QhG QKw.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qcv Qagd Qbr QaF QaJ.
Import QND Q8m Qjb QaP.
Import QacA.
Import QXc QRT.
Import QnH.

Import QHM QHN.
Import QO2 Qt4 Qxf QiM.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz.
Import Qaop.
Import QaMH QaA1.


Import QbN.
Import QaHn QMu Q7R.
Import Qast QacV Qajz Qj6 Qag6.


Import Qcd QeE Qjc Qim QbW Qbx Qc9.
Import QfC Qf1 Qcm QaS QbC QEc.
Import Qadg.
Import Qbnd.
Import Q57 QMt QKy Q9N Qce Qy7 QaFe Qm7.
Import QgW QsA.



Import Qbb0 QUR QaEx QaoK QPB Q4a QVo Qbej QaU8 Qa0W Qa9n Qa0V QaMg Qble Qakf Q7v QagG QaeK Qadv.
Import QbnI Qaci QbZ.
Import QclX QbA Qcj QbW2 QaA QCy QY QT Qb1 Qkj Qwd Qau Qan QZ Qaj QFx QaI QQ QaQ Qa6 Qfc Qyu QmN Qab Qai Qbq QawS Qaf QagQ QJ QaW Qa5n Qac Qft Qaa QN QiN QG Qahn Qad Qbo QU5.
Import Qa4x QcwK QdHi QdHj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Ykeb input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
evaluate(preparation,s)=(None,t) ->
Ybf s child msg ->
Yj t child 16=Word(n2w 0) /\Yj t msg 32=Yj s msg 32 /\Ybf t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Links.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YbIp input ctxt s0 k s child D
(Yn _ _ _ _ _ _ Root(YpP s))(proj1(proj2 Layout)))as Height.
destruct(YaQ YI preparation s)as(work & Wk).
destruct(YCh s t work(proj1 M)Run Wk)
as[(Same & _)|(depth & finish & rv & i & Cde & Eq & PrepRun & _ & EndPrep & _ & Dd & Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
split;[unfold Yj in *;rewrite Mem;exact Height|split;[unfold Yj;now rewrite Mem|exact(Ym7 s t child msg Mem Links)]]. }
pose proof(Ybiy s)as Prep.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yo;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|
exact(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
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
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaF,dispatch))))by(pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:Yf0 dispatch(child+n2w 112)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal(@memory _ _)Frame).
assert(Slot:forall j,j<=232 ->Yf0 dispatch(child+n2w j)%w).
{ intros j Fit;apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))as Here.
assert(Words:forall base off,Yj ended base off=Yj dispatch base off ->Yj t base off=Yj s base off).
{ intros base off Same;unfold Yj in *;now rewrite MEnd,EndMem,Same,DispatchMem,Mem. }
split;[|split].
- rewrite(Words child 16);[exact Height|].
exact(Yhfs input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 16 D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia))ltac:(cbn;auto) (Slot 16 ltac:(lia))Eval).
- apply Words.
exact(Yltb input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia)) (Slot 112 ltac:(lia))Eval).
- assert(Pair:forall j,j=168 \/j=176 ->Yj t msg(j-16)=Yj s msg(j-16) /\Yj t child j=Yj s child j).
{ intros j J;destruct(Yi4T input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Here
U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Slot 168 ltac:(lia))J(Slot j ltac:(destruct J as[->| ->];lia))Eval)as(Wm & Wc).
split;apply Words;assumption. }
destruct(Pair 168(or_introl eq_refl))as(MA & CA).
destruct(Pair 176(or_intror eq_refl))as(MK & CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybf,Y8;unfold Yj in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End Qccz.

Module QdHk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QalP Ql8 Q9b Qbwj Qaq QcP QaA Qsw Qas QEJ ProtectedGlobal Qah Qa2 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qcvo QmF QaR Qv9 QatL.
Theorem YlSl {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
YZ s bs tx msg fence first owns ->
YEc s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
YZ t bs tx msg fence first owns /\
YEc t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yku(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YbxO s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(YgyI s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg ltac:(lia)_ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End QdHk.

Module QcMq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj QatL Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC Qage QaA QrB Qsw QDw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import QzJ QdHk.
Theorem YeNw {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\table_heap_frame s en packet stop /\
YaR en bs tx msg fence first(Yag owns packet stop) /\
YfN en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=Yc7z bs pl rows n bo arr tx log buf cell directory msg fence first floor(Yag owns packet stop)in
Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YbK8 s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Y9E s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(Ye3P mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt & Pc).
destruct(YlSl post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt & Lc & Words).
split;[exact(Ye3P last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End QcMq.

Module Qa4C.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QcMq QzJ.
Theorem Ybkd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
YfN process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=Yc7z bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
Inv mid ->Inv returned /\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YdS2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(Y6O input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(Yage input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeNw wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(Yzl call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(Y3n wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YBJ wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YNe wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(YYP wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yaj process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in *;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:Yg4 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in *;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaN _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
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
assert(TargetData:exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qa4C.

Module Qc7j.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjN Qcj QY QU QaM QcQ QaQ Ql8 Q8o Qbt Qai Qe7 QbD Qaf Qde QJ QbA QDD Qe4 Qft Qaa QN QG QOk Qam QiH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Parameters SourceSemantics.
Lemma Yf7X input ctxt s0 k lower s t frame msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->

evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
((forall i,i=152 \/ i=160 ->exists tab,Yj s msg i=Word tab /\w2n tab+88<=scratchStart) ->
Ybf after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgP _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b & z & Path & At & _ & E).
destruct(YrI _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y8j L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(YYy _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBe _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Yb67 s b msg Path Msg)as(Bm & Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
destruct(YaXr input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs)as((tb & _ & H168 & H152) & L176 & _).
split;[|exact L176].
unfold Y8;unfold Yj in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End Qc7j.

Module QcwL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QaA QbR QCy Qas QY QagH QT QU Qb7 QbC Qan QaE QaI QaQ Qa6 QmN Qbt Qai QbCN Qa0X Qaf QagQ QJ Qa5n Qac QcP Qft Qaa QN QG Qrk QbJ Qa4C QU5 Qsw.
Import Qc7j Qalr Qcj QcwK Q4B.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yi5Z input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->
exists after before last packet tx log buf dir floor msg fence first stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\Ya after(strlit "msg")msg /\
reached Yax after prepared ready /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YaR ready bs tx msg fence first owns /\
YfN ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\Yj ready child 16=Word(n2w 0) /\
Yj ready child 112=Word msg /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj ready msg 32=Word ptr) /\Ybf ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
forall y f z,reached body sys Yax y ->
evaluate(Yax,y)=(Some(panSem.Return(ValWord f)),z) ->
Ya y(strlit "msg")msg /\Yj ready f 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj ready msg 32=Word ptr) /\Ybf ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
YfN process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(Ybkd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process & mid & opened0 & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Tmid & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room & Ext & _).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YaQt input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Root Body)Name Empty Reservation Inputs C Process Tmid)
as(other & last0 & TailAt & Tail0 & _ & _ & _ & Msg & Layout & _ & Link & Env & Handle & Recipient & _ & Wa & _).
assert(other=y).
{ apply(YLP sys other y(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body TailAt)(YpP other)).
- exact(Yn _ _ _ _ _ _ Hit(YpP y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(Yf7X input ctxt s0 k lower process mid f msg D Un Pn
(Yn _ _ _ _ _ _ Root Body)Name(proj1 Empty)Process Tmid)as(a & z0 & Open & _ & Links).
assert(a=y).
{ apply(YLP sys a y(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body Open)(YpP a)).
- exact(Yn _ _ _ _ _ _ Hit(YpP y)). }
subst a.
exact(Yi5V input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log(builder buf)fence first
D Root Hit U P ltac:(rewrite Run;exact Time)Layout Link Env Recipient
(YzY y bs tx msg fence first _ _ Cover Wa)Order Front Handle Eval Scope(Links(Yb3J process bs tx msg fence first _ Warm))). }
destruct(YgFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(Yahc sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YD launch opened /\
YaR launch bs tx msg fence first(QbC.Yag
(YR bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YfN launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & YHB & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(Yaif sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_ & _ & _ & _ & Room & Ext & Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg & Height & Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End QcwL.

Module QcMr.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QaA Q9m QaB Q3j QjB Qh0 QCy Qas QT Qah QU Qb7 Qbd QeM Qau Qax Qaj QaN QaD QQ QcQ QaQ QmN Qbt Qab Qai QbD QJ QLi Qo8 Qcn Qac Q3v QgK QeW Qap7 Qgh Qaa QN Qaq Qar QG Qmd Qaz Qwf QbJ Qad Qbo QcX.
Import QcH.
Import QY QZ QvR Qvm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example wrapper_ws_check:keeps_key(strlit "ws")Ynx Ybe=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ylsz input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists en mid frame msg te fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en /\
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg /\Yg4 en msg te /\
Yj en msg 40=panSem.Word(n2w 30000000) /\YfK en msg bs /\
(exists before returned out entry,
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX before /\
Ya before(strlit "out")out /\Yl before=Yl returned /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry /\
reached Ybe entry Ycl en /\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR en tx world item /\Yb7 en world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB en world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yfcz input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(wrapper & last & msg & fence & first & Site & Wrap & Exit & Time & Msg & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap0 & Warm & Gaps & PrefixCache).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(YcsD wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(YaH _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yj wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(YcWH start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YQQ start lower M(Yad _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YJC start wrapper msg lower M(Yad _ _ _ D)Root U P ltac:(lia)Msg)as(ptr & Low & Region & Cell).
destruct(Y6O input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:Yg4 wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(Yage input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:YaV entry bs pl rows n bo arr tx log builder)by exact G.
destruct(YcGS entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:YcR en bs pl rows n bo arr tx log builder msg fence first)by(exact(YBJ entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfK en msg bs)by(exact(YYP entry en msg bs h stop Inputs Prefix(YNe entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mw:code entry=Yi)wrapper_ws_check E)). }
pose proof G0 as(hp & _ & _ & Ptr & _ & _ & BT & Th & _).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia)Ws Cached Pl ltac:(lia))as(Cen & Pen).
assert(PaidEn:Yj en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(YNe entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply YaS|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(Ybiw entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop(Yxj world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl) (PrefixCache kb LowKb))Prefix Ws).
Qed.
End QcMr.

Module QclY.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA Q7R QjB Qh0 QCy Qas QY QT Qah Qkj QU Qb7 Qax QaD QaQ Qfc QmN Qbt Qai Qaf QJ QaW Qcn Qac Q3v QgK QeW QcMr Qft Qaa QN Qaq Qar QG Qmd Qaz QbJ QdE Qad Qbo QcX.
Import QcH.
Import QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynx Ycl=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhe5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists en after last frame msg te fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en /\
reached Ycl en Yax after /\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\
opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\
Yj after msg 40=panSem.Word(n2w 30000000) /\Yc8 after frame msg /\YfK after msg bs /\
(exists before returned out entry,
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX before /\
Ya before(strlit "out")out /\Yl before=Yl returned /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry /\
reached Ybe entry Ycl en /\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR after tx world item /\Yb7 after world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
YbB after world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as Cs.
destruct(Ylsz input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & mid & frame & msg & te & fence & first & Visit & Body & Name & Empty & Paid & Inputs & Cont &
tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap & Warm & Gaps & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(YcsD en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(YdgD input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P(Yn _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))
as(after & last & At & Ret & Names & Layout & Packet & Link & EmptyAfter & G & h & Fr & Handle).
pose proof(proj2(Yam _ _(proj1 decoder_keeps_ws)_ _ _ _
(YN _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.

pose proof Active as(h0 & old & fresh & Ptr & _ & _ & Before & After & _).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as <-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia)WsAfter Cached Pl ltac:(lia))as(Ca & Pa).
pose proof(YaN _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(YNe en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(YYP en after msg bs h h Inputs Fr
(YNe en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(YBJ en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(Ybiw en after world item kb bs pl rows n bo arr tx log builder msg fence first h h(Prefix kb Low)Fr WsAfter).
Qed.
End QclY.

Module QccA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QY QT QU Qb7 Qan Qap Qb80 QaQ Qai QLG QJ QaW QeW QclY Qaa QN QG Qbh QgS Qaz Qcg5 QkO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yf72 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
w2n YF<=w2n bs ->
exists post frame rec fee,
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post /\
(exists last,evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last)) /\
YG frame /\w2n rec+104<=w2n frame /\Ypc post frame rec /\
spendable post frame+fee=30000000.
Proof.
intros D start At U P Cut Run Prior Cache Lo Sponge.
destruct(Yhe5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Prior Cache Lo)
as(en & after & last & frame & msg & te & fence & first & Site & Tail & Exec & Time & Names & Layout & Packet &
Link & Env & PaidA & Handle & ArgsA & Caller & tx & log & buf & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Wa & Records & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaN _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YeAR input ctxt s0 k after frame lower D Un Pn(Yn _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(Yj after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
destruct(Yhfi input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(conj Lo Bound)Sponge Handle Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(Ybh after frame 64<3000)in Normal;unfold Ybh in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybh in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
destruct Exit as(post & Path & Same & Up).
destruct Layout as(Fr & _ & r & Cur & Gap).
rewrite(proj1(proj2 Root))in Cur;injection Cur as <-.
exists post,frame,rec,fee.
split;[exact(Yn _ _ _ _ _ _ Child Path)|split;[now exists last|]].
split;[exact Fr|split;[exact Gap|split;[exact(YaK1 finish post frame rec Same Rt)|]]].
unfold spendable,Ybh,Yj;rewrite(f_equal fst Same:memory post=memory finish);exact Balance.
Qed.
End QccA.

Module Qc7k.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import Qb9j QbNQ QjD Qapv QbJ QaN Qb2 QU QkV Qap QaE QY Qau.
Theorem YhfV input ctxt s0 k sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YDI sys ->Ya sys(strlit "target")target ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->YD s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
Yj s child 112=Word msg ->Yj s msg 136=Word(n2w 0) ->
(Yj s msg 168=Word(n2w 1) \/Yj s msg 104=Word target) ->
(Yj s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\(exists u,caller_path(Ylj "frame_start")Ycq u prepared s /\YjC u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YgFN input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YayC input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names & _).
assert(A:YD launch child)by(unfold YD;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaN _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Ycq,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YUF input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:YjC launch child).
{ refine(Ye9m s launch child rec msg target(YN _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch(Yn _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(YsU child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(Yn _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qc7k.

Module QcwM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXg QbNP QeG Qsw QaA QcP Qas Qap QaE Qai Qcl QaM QjN Qaa Qac Qag QaW QaQ QaB QaK QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import Qb9j QbNQ QjD Q7E QbJ QaN Qb2 QU QkV Qap QaE QY Qau.
Import QbXh Qa5n Qc7k Qapv QU5 Qb7 QbR Qbt Qft QagH Qadv QFx QbfV QaA Qad QbXi QaFA QZd Qsw.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ylt7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YDI sys ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->YD ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=QbC.Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
YaR head bs tx msg fence first owns /\YfN head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(Ylj "frame_start")Ycq u prepared ready /\YjC u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YgXf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(Yahc sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YD launch opened /\
YaR launch bs tx msg fence first(QbC.Yag
(YR bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YfN launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & YHB & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(Yaif sys ready launch C Scope(Yn _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yj ready msg 168=Word(n2w 1) \/Yj ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yj ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(YhfV input ctxt s0 k sys ready t child lower msg target D(Yn _ _ _ _ _ _ Out Sys)Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=QbC.Yag(YR bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(Yc2o input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(YY8 _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YVj sys actual head C(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ Visit Site))(Yn _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End QcwM.

Module QdHl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QaNl QTB Qbb QON QbM Qas QjO Qd2 QVJ Qcq QY QT QU QbC QZ Qb5 QalF QQ QuG Qbn QcU QckY QaLh Qalu QmF QaG Qaq Qar Qfv QaO Qad Qa4 Qbm QaT Qcd Q6V.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
 
Theorem Yi6f(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yabr s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp /\Yv row=dst /\YaM t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yati s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yczc s dst key hp item Supported H ltac:(congruence)RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YeFD s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & _ & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yb31 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+ change(memory s(tx+n2w i)%w=Word(Yv item))in Same;congruence.
+ unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.

Lemma Yi6M {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (owns:word 64->N->Prop)tab key rv:
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped en ->Ybr en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) ->
undo_key en tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists old,Ya en(strlit "value")old /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Ybr fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init(off & I & Slot)Undo T K[Delete|(old & V & Put)];
destruct(YUJ off I)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
- destruct(YdQ3 en fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns spec tab rv
(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init)Tin Mut Slot M T Delete)
as(G & C & _);[|exact(conj G C)].
intros _ hp row H((_ & Field) & _)Ready.
exact(proj2(proj1(Yfgq en tab key hp row Undo H ltac:(congruence)Ready))).
- exact(proj1(proj2(Yi6f false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns
Cover M Init Tin Mut(YbxR en tab key Undo)Slot T K V Put))).
Qed.
End QdHl.

Module QaXc.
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
Import QaA QgD QalQ Qpa QaNl QTB Qas QY QU QzN QuV QrK Qj8 QdL QQ Qaoq Qac Qb9A QAv QbN6 QbSK QaNm QHP QaR QN Qar Qad QcC.
Import QT QxQ Qim Qjo QkQ Qaq Qa2 QhU.
Import Qb9 Qb2W QcFw QaD.
Import QbN7 QdHl QcU Qic QbC Qbo Qr3 QhX.
Import QaO.
Import QaKA.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>YlH x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).

Definition Ydzq(w:state 64 F)prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
YfM prior tab ->YtL en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->
List.In r items ->Yv r=tab ->undo_key en tab key ->
mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Cat fin.

Theorem Yi5v(w u:state 64 F)address prior wv:
let builder:=BuilderKeyBuffer buf in
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped w ->Yau w ->Reg w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->Ydzq w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:YPF(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(YBL w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(Yv q));unfold sourceBase in Low;lia. }
pose proof(Yc8D w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(ExtEn:YtL en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold Yo in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(Yqk en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(YdxG w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(YgJ w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h
Mw Init(Cover _ _(or_intror(conj eq_refl eq_refl)))Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(YfV fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_ & Ev)|(_ & Ev & Value)];[now left|right;split;[|exact Ev]].
unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
destruct Which as[Slot|(Registered & _)].
- refine(Yi6M en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv
Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r & Ir & E).
split.
+ pose proof(YgCx w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(Ya1 u fin bs tx msg fence first(eq_sym FrU)owns
(proj1(proj2(Move Mw Links LiveW Guard Nz B))owns(proj1 Init))).
+ exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.

Import Qabi Qv2 QQO QdI Qdf Qi8.
Theorem YcTr(en last:state 64 F)address prior:
let builder:=BuilderKeyBuffer buf in
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped en ->Yau en ->YbH bs tx log bo arr floor ->
YqY en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->Reg en ->
(forall w,witer journal_guard journal_body en w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Ydzq w prior) ->
Reg last.
Proof.
intros builder Cover Room M Links Bounds(rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv)W Init Inner.
pose proof Bounds as(Before & After & Bo & Arr & _).
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & RegBounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(YJ2 en w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live0 Wi)as(Mw & Lw & _).
pose proof(Yak2 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(Yi5v w u address prior wv Cover Room Mw Lw IH Live Guard Nz B(Inner w Wi Live)).
Qed.

Import Qep Qi0 QgD.
Definition Yf7Q(a ep:state 64 F) :=
forall e last,
Yl e=Yl a ->Yl ep=Yl last ->
witer journal_guard journal_body e last ->
exists address prior,
YqY e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
Ydzq w prior.

Theorem Yb0I(a ep:state 64 F)frames:
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->mapped a ->Yau a ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
Yf7Q a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(Y7I a ep(proj1 Ma)Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(YfV a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address & prior & Live & Steps).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
apply(YfV last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(YcTr e last address prior Cover Room Me(Yb8 a e Fe Links)Bounds
Live W(YfV a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init)Steps).
Qed.
End Journal.
End QaXc.

Module Qa0q.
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
Import alignment.
Import Qc4 QaA QfR QTB QbM Qas QiI QgC QT Qa2 QU QdJ QzN QuV QhX Qr3 Qj8 QQ QuG QakT Qac QaXc QbN6 QbSK QME QcU Qjo Qmy Qi8 QaR QN Qaq Qar Qad Qa4.
Import Qd2 QlH QF9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
 
Definition Yeyz {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling :=
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\
Y2S s hp dir parts records zones ceiling).

Theorem Yi5T {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
mapped s ->YZ s bs tx msg fence first base ->
Yeyz s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
YeRa s t bs tx base ->
(forall hp parts records zones index,Yo s hp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->Yay s hp index ->
YcF s hp dir parts records zones ->
Y2S s hp dir parts records zones ceiling ->
forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall x,YA b len x ->memory t x=memory s x) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M(h & os & fs & ws & Lay)Cat Dom Byte Accounts Index Peer Keep.
refine(Yd2H s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe(Protected & Reads).
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _).
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(YuV s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(YuV s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx
(Yz2 s hp base _ _(fun r I=>in_or_app _ _ _(or_introl I))Group))as(top & Pt & Grow & Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply Y0Z|split]].
- refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Accounts _).
intros b len Seg;exact(Keep b len(or_introl Seg)).
- split;[|exact Protected].
intros b len x[(-> & ->)|[(-> & ->)|(r & [->|I] & Seg)]]Within.
+ apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+ apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+ exact(Keep b len(or_intror Seg)x Within).
+ exact(Words b len x(or_intror(ex_intro _ r(conj I Seg)))Within).
Qed.

Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>Ybr x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).

Definition Yf7P(w:state 64 F)prior :=
forall count en fin tab key old rv items r,
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
YfM prior tab ->YtL en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->
List.In r items ->Yv r=tab ->undo_key en tab key ->
mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(Ya en(strlit "value")old /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Yeyz en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tab).

Theorem Yi5r w prior:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Yf7P w prior ->
Ydzq bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(Yd8 en bs tx msg fence first _ owns(proj1 Init)Cover)as R.
pose proof R as(h & os & fs & ws & Lay).
pose proof Lay as(H & Al & Lim & _).
destruct(YBL en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items r Ext I h os fs ws Lay)as(Ready & _).
assert(Arg:Ya en(strlit "t")(Yv r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=Yae false ->
FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_ & Put)].
- exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Del).
- exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Put). }
assert(Inv:memaddrs fin=memaddrs en /\be fin=be en).
{ destruct Run as[Ev|(_ & Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _);auto. }
refine(Yi5T en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded
(proj1 Inv)(proj2 Inv)(Names _(or_introl eq_refl))(Names _(or_intror eq_refl))_ _).
- destruct Run as[Del|(V & Put)].
+ refine(YdLP en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_intror eq_refl)_ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+ refine(YdLP en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_introl eq_refl)_ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir(Pieces & Index)b len Part x Cell.
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Gap:Yat(fun d k=>Yea en hp dir parts records zones d k \/YV index d k)r).
{ intros d k c size P Target;left.
pose proof(YqX en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with(w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V & Put)].
+ apply(Yu7 en fin r hp rv Ready(proj1 M)Arg Del).
intros(c & size & Target & Within).
pose proof(Gap b len c size Part Target);unfold YS in *;unfold YA in *;lia.
+ assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(YmL en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L & W & Wide & Content);exact(YgU _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low & Width & Bound).
exact(YjU en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound
(proj1(YeZ _ r)Gap b len Part)Cell).
Qed.
Definition Yf78(a ep:state 64 F) :=
forall e last,
Yl e=Yl a ->Yl ep=Yl last ->
witer journal_guard journal_body e last ->
exists address prior,
YqY e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\
forall w,witer journal_guard journal_body e w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
Yf7P w prior.

Lemma Ya40 a ep:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Yf78 a ep ->
Yf7Q bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address & prior & Seed & Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(Yi5r w prior Cover(Steps w Prefix Live)).
Qed.
End Journal.
End Qa0q.

Module QUW.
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
Import alignment.
Import Qc4 Qd2 QlH QdJ Qxe QNX Qa0q QHk Qrh Qbpj QN Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yf7U(s:state 64 HostMemory.HostMemory)hp dir parts records zones(fence:word 64):
YcF s hp dir parts records zones ->
Y2S s hp dir parts records zones(w2n fence) ->
YPh s dir fence(dimword 64) ->
let rs:=Ysr s hp dir in
let zs:=YcTE zones fence(dimword 64)in
YcF s hp dir parts rs zs /\
Y2S s hp dir parts rs zs(w2n fence) /\
(forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\
forall c k,Ycr parts records zones c k ->Ycr parts rs zs c k.
Proof.
intros D(Read & Ix)Gap rs zs.
pose proof(Yf8m s dir fence(dimword 64)Gap hp(proj1 D))as Buff.
assert(Low:forall c k,Yea s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k(YFP _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(YJX _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Ywv k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;auto.
* intros ad k c n A((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[exact Old|lia].
* intros ad peer k c n A B((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold YS in *;lia.
* intros ad peer k j A B Diff c n q r((b & m & J & L & U) & _) ((v & t & V & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YS in *;lia.
* intros ad k c n A((b & m & J & L & U) & _);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+ intros ad k p len A(_ & Clear);unfold YS in Clear;pose proof(w2n_lt p);lia.
+ intros c n(Cover & Ad & Zone);split;[exact Cover|split].
* intros ad A;exact(Ad ad(A _ _ _ D)).
* intros ad k q r A((v & t & V & X & Y) & _).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YS in *;lia.
Qed.

Theorem YeyA(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:
Yeyz s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n fence) ->
YPh s dir fence(dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Reads) & IX)Gap.
destruct(Yf7U s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(Ysr s hp dir),(YcTE zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End QUW.

Module QaAF.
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
Import alignment.
Import Qc4 Qd2 QlH QdJ Qxe QNX Qa0q QHk Qrh Qbpj QN Qaq.
Import QUW QcU Qv9 QaR Qes QlT QcP Qsw Qar QhX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yi4u(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:
YfN s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->
YPh s dir fence(dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(Ye5D s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)as(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(IX:forall b len,YV index b len ->YS b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(Yf7U s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(Ysr s hp dir),(YcTE zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.

Theorem Yezd(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
YPh s dir tx(dimword 64) ->Ybx s msg ->
Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room(h & ps & rs & zs & D & Gap) (A & K).
pose proof M as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:YPh s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold YS in *;left;pose proof(w2n_lt b);lia. }
pose proof(Yi4u s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(YdQV s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(YAW s bs tx msg fence first owns M)Own Fit Bounded A K)
as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & _) & IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End QaAF.

Module Qb4U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa1 Qbj QbE Qa5 Qcy QiS QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

 
Section Forward.
Context {F:Type}(Live:state 64 F->Prop).
Inductive live_path:state 64 F->state 64 F->Prop:=
| done_path a:live_path a a
| more_path a b c:evaluate(YU,dec_clock a)=(None,b) ->
Live a ->(Yal Yap b=true ->Live b) ->live_path b c ->live_path a c.

Lemma YiO5 head y:live_history Live head y ->live_path(YcY head)y.
Proof.
intros H;induction H as[|a b H P _ _ Step A B];[constructor|].
clear H;induction P as[|x m n St Lx Lm Path IH].
- exact(more_path _ _ _ Step A B(done_path _)).
- exact(more_path _ _ _ St Lx Lm(IH Step A)).
Qed.

Lemma Yf8f head x:QbE.driver_prefix head x ->
forall y,live_history Live head y ->clock y<clock x ->live_path x y.
Proof.
intros Past;induction Past as[|a b P IH On Step];intros y H Lt.
- exact(YiO5 head y H).
- destruct(Qcy.YeF a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(IH y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact Tail.
Qed.

Lemma Yey4 head x y:
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
live_history Live head y ->Live x /\Live y.
Proof.
intros P On Step Again H.
destruct(Qcy.YeF x On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock y<=clock x-1)in Less.
pose proof(Yf8f head x P y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-;exact(conj A(B Again)).
Qed.
End Forward.
End Qb4U.

Module Qul.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YcoZ(p:prog 64):bool:=
match p with
|While(Cmp NotEqual(Var Local k) (Const _))_=>bool_decide(k=strlit "go")
|_=>false end.

Local Example history_loop_checks:
forallb(YaE YcoZ writer_family)(functions guestAst)=true /\
YjK[]Yax=true /\YhO Yax=true /\
excludes_site YlV Yl9 Yax=true /\YcoZ Ycc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yey5 {F}(s head x:state 64 F)low:
code s=Yi ->YaG low(globals s) ->reached Yax s driver head ->
QbE.driver_prefix head x ->YaG low(globals x).
Proof.
intros Code Init At Pr.
destruct history_loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached Yax s p z ->YJ p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0 Yax s low Code NoReset YcoZ Table Marks Pure Init
Ycc x(Yn _ _ _ _ _ _ At(Ycf head x Pr))Mark).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y3w(head:S)lower:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<clock y ->
forall hp ws item next,Yo x hp ->YaA x ws item ->YaA y ws next ->
Y5l x y ws(Yv item) ->Yo6 hp item next.

Lemma YdKz(s head:S)lower(packet:word 64):
code s=Yi ->YaG(w2n packet+96)(globals s) ->
reached Yax s driver head ->Y3w head lower ->YcuF head lower packet.
Proof.
intros Code Init At Carry x y Pr On Step Again Lt hp ws item next H Old New Change.
split;[|exact(Carry x y Pr On Step Again Lt hp ws item next H Old New Change)].
destruct(Yey5 s head x _ Code Init At Pr)as(h & Ptr & Bound & _).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-;exact Bound.
Qed.
End Qul.

Module QdHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qku QcH QaIu QY Qfq Qb8 QaK QZ Qdi Qa1 Qbj Qca Qak Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab QaH QcO Qor QJ Qac Qul Qo7 Qaa QN Qar QG Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yjh9(x y:S)hp ws item base:
Yo x hp ->YaA x ws item ->base<=w2n ws ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
~Y5l x y ws(Yv item).
Proof.
intros Hp(h & Ptr & _ & _ & Low & Ready)Start Keep.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
pose proof Ready as(_ & _ & _ & Room & _).
pose proof(Ykw x hp ws item Low Ready(Yv item)88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & Bound).
pose proof(w2n_lt hp).
intros[Diff|(i & J & Diff)];apply Diff;unfold Yj;apply Keep.
- rewrite Yq by lia;lia.
- rewrite Yq by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yq by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yq by lia;lia.
Qed.

Definition YkGh(start head:S)lower:Prop:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<clock y ->
source_work YI YU(dec_clock x)=Some j ->
YRD start x ->
forall hp ws item next,Yo x hp ->YaA x ws item ->YaA y ws next ->
Y5l x y ws(Yv item) ->
let Goal:=Yo6 hp item next in
(YbM(dec_clock x)y j ->Goal) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->Goal).

Theorem Yi6c(start head:S)lower:
mapped start ->reached QG.entry_call start driver head ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
YRD start x) ->
YkGh start head lower ->Y3w head lower.
Proof.
intros M At Heads Cases x y Past Enabled Run On Time hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past Enabled ltac:(lia))as Head.
destruct(Qcy.YeF x Enabled)as(w & Guard & NZ & Cl).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(Cases x y j Past Enabled Run On Time W Head hp ws item next Hp Old New Change)as(Clean & Other).
destruct(classic(YbM(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
apply(Other pc u op NC Pc Site Fetch Call End).
intros Price.
destruct Head as(ev & rec & tail & root & stack & Exec & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl Exec)as Ea.
pose proof Old as(h & Ptr & _ & Hi & _).
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
destruct(YEK a u ev rec hp op Price Fetch(path_mapped _ _ _ _ M Site)
Fe(Ycz a ev rec Ea)Gap(proj1 Ea)Hp Hi Call)as(_ & _ & Keep).
refine(Yjh9 x y hp ws item 0 Hp Old(N.le_0_l _)_ Change).
intros addr _ Fit;rewrite(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u).
exact(Keep addr Fit).
Qed.
End QdHm.

Module Qb4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcH Qf3 QaIu Qau Qan QaK Qdi Qa1 Qbj Qca Qak Qaj Qc6 QaD QbE Qa5 QQ QaQ Qai QcL QaH QcO QJ Qac Qul QdHm Qje Qo7 Qacv Qaa QN Qar QG Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ydfo(start head:S)lower bs pl rows n bo arr tx log buf msg fence first:Prop:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<clock y ->
source_work YI YU(dec_clock x)=Some j ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
forall hp ws item next,Yo x hp ->YaA x ws item ->YaA y ws next ->
Y5l x y ws(Yv item) ->
let Goal:=Yo6 hp item next in
(YbM(dec_clock x)y j ->Goal) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->~Ybio a op ->Goal).

Theorem YcS5 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
YqW start bs pl rows n bo arr tx log buf msg fence first x) ->
Ydfo start head lower bs pl rows n bo arr tx log buf msg fence first ->
Y3w head lower.
Proof.
intros D start At U P Front Before After Heads Cases.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
apply(Yi6c start head lower M At).
- intros x Past On Lt;exact(proj1(proj1(Heads x Past On Lt))).
- intros x y j Past On Run Next Low W _ hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past On ltac:(lia))as Inv.
destruct(Cases x y j Past On Run Next Low W Inv hp ws item next Hp Old New Change)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(Ybio a op))as[Placed|R];[|exact(Other pc u op NC Pc Site Fetch Call End No R)].
destruct(YhrC a op Placed)as(Kind & Buffer).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj1(YeTU input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Inv))as(w & q & A & B).
destruct(live_cache_unique x ws item w q Old A)as(E & F);subst w q.
destruct(live_cache_unique y ws item ws next B New)as(_ & Eq);subst next.
intros b len _ _ _ Gap;exact Gap.
Qed.
End Qb4V.

Module QaWj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcH Qho QaIu QY QaK Qdi Qa1 Qbj Qca Qak Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QcO Qor QJ Qac Qb4U Qb4V Qp8 QiS QV4 Qje Qo7 Qacv Qvw QN Qar QG Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YqW start bs pl rows n bo arr tx log buf msg fence first.

Definition YcCO(x y:S):=
Yhu bs pl rows n bo arr tx log buf msg fence first y /\
(lower<clock y ->forall hp ws item next,Yo x hp ->YaA x ws item ->YaA y ws next ->
Y5l x y ws(Yv item) ->Yo6 hp item next).

Definition YcTD(Live:S->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbM(dec_clock x)y j ->YcCO x y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->reached driver head Yz a ->List.In(w2n op)Yfi ->YcCO x y).

Lemma YcTC(Live:S->Prop):
mapped start ->YjL head lower Live ->
Yblo head(lower+1)Live ->
YcTD Live ->
YdZT start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
( (forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
live_history Live head x) ->
Ydfo start head lower bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros M Fuel Buff Writers.
assert(H:forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->
Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbM(dec_clock x)y j ->YcCO x y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->~Ybio a op ->YcCO x y)).
{ intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean & Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
destruct(Qcy.YeF x On)as(_ & _ & _ & Pos).
assert(Time:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head Yz a)
by exact(YlC _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(YbLD a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold Ybio.
+ now left.
+ right;now left.
+ right;right;now left.
+ right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YFs start a x(proj1 M)Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
}
split.
- intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(H x y j Past On Run Next Low W Lx History Ly Old Diff)as(End & Call).
split;[intro C;exact(proj1(End C))|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj1(Call pc u op NC Pc Site Fetch Exec Back No Rest)).
- intros Ready x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(Yey4 Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yl y<>Yl x).
{ intro E;revert Change;unfold Y5l,Yj.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
destruct(H x y j Past On Run Next ltac:(lia)W Lx(Ready x Past On ltac:(lia))Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C)Low hp ws item next Hp X Y Change)|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj2(Call pc u op NC Pc Site Fetch Exec Back No Rest)Low hp ws item next Hp X Y Change).
Qed.
End Joint.
End QaWj.

Module Qxc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qan Qbj QaD QbE Qa5 QQ QaQ Qcy Qai QJ Qb4U Qul Qb4V QaWj Qp8 QiS Qje Qvw QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YbqR(Live:S->Prop)head last:
live_history Live head last ->
forall x,QbE.driver_prefix head x ->clock last<=clock x ->
live_history Live head x.
Proof.
intros Past x Prefix;induction Prefix as[|a b P IH On Step];intro Time;[constructor|].
destruct(Qcy.YeF a On)as(w & _ & _ & Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(Yf8f Live head a P last Past ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as <-.
exact(history_next Live head a b(IH ltac:(lia))P On Step A B).
Qed.

Theorem YeSz input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjL head lower Live ->Yblo head(lower+1)Live ->
YcTD start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
live_history Live head x ->YqW start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->Y3w head(clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(YbqR Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(YcS5 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- refine(proj2(YcTC start head cut bs pl rows n bo arr tx log buf msg fence first Live M _ _ _)Ready).
+ intros x Pr On T;exact(Fuel x Pr On ltac:(lia)).
+ intros x Pr On T;exact(Buff x Pr On ltac:(lia)).
+ intros x y j Pr On Run Next Low W Lx H Ly Old Diff.
destruct(Writers x y j Pr On Run Next ltac:(lia)W Lx H Ly Old Diff)as(End & Call).
assert(Lift:YcCO lower bs pl rows n bo arr tx log buf msg fence first x y ->
YcCO cut bs pl rows n bo arr tx log buf msg fence first x y).
{ intros(C & Rel);split;[exact C|intro T;apply Rel;lia]. }
split;[intro Cleanup;exact(Lift(End Cleanup))|].
intros pc u op a NC Pc Visit Fetch Eval Eq No Here Byte.
exact(Lift(Call pc u op NC Pc Visit Fetch Eval Eq No Here Byte)).
Qed.
End Qxc.

Module QoQ.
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
Import extra.
Import HostMemory.
Import Qig QcH QbwY QaIu Qah Qa1 Qbj Qc6 QbE Qa5 QQ Qab Qo7 QN Qaq Qar Qad.
Import Qxc Qul QnF QiS Qi0 Qac Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition Yf9(sel:word 64->N->Prop) (s:S):=
forall ws item,YaA s ws item ->forall p len,sel p len ->
forall c k,YV item c k ->YS p len c k.

Lemma Y9U sel(x y:S):Yl y=Yl x ->
Yf9 sel x ->Yf9 sel y.
Proof.
intros E H ws item L;apply(H ws item).
change(YaA(Yl x)ws item);rewrite <-E;exact L.
Qed.

Theorem Yb45 head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)sel:
mapped head ->
(forall a,Ydx Live head a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall last,live_history Live head last ->lower<clock last ->Y3w head(clock last-1)) ->
Yf9 sel head ->
(forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx) ->
forall a,Ydx Live head a lower ->Yf9 sel a.
Proof.
intros M Stored Move Seed Bounds a(x & Prefix & On & Time & Eq & Hist).
apply(Y9U sel x a Eq).
clear a Eq.
induction Hist as[|a b P IH Past Enabled Step La Lb].
- exact(Y9U sel head(YcY head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock b<=clock a-1)in Le.
specialize(IH Past Enabled ltac:(lia)).
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Past Enabled Step La Lb).
assert(Origin:Ydx Live head a lower).
{ exists a;split;[exact Past|split;[exact Enabled|split;[lia|exact(conj eq_refl P)]]]. }
destruct(Stored a Origin)as(frames & (ws & item & _ & _ & Cache & Tables) & _).
intros w next New p len Sel c k Seg.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M(Ycf head a Past))as Ma.
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(Y5l a b ws(Yv item)))as[Change|Same].
+ pose proof(Move b Hb ltac:(lia)a b Past Enabled Step On ltac:(lia)hp ws item next Ptr Cache New Change)as Carry.
destruct Tables as(h & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Bounds p len Sel)as(Lo & Size & End).
exact(Carry p len Lo ltac:(lia)ltac:(lia)(IH ws item Cache p len Sel)c k Seg).
+ pose proof(YaGD a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache p len Sel c k Seg).
Qed.
End QoQ.

Module QZs.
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
Import alignment.
Import Qc4 QaA QfR QTB QbM Qas QiI QgC QT Qa2 QU QdJ QzN QuV QhX Qr3 Qj8 QQ QuG QakT Qac QaXc QbN6 QbSK QME QcU Qjo Qmy Qi8 QaR QN Qaq Qar Qad Qa4.
Import Qd2 QlH QF9.
Import Qgp Qbx QdU Qalx QlT QaG QjS QdI Qaz Qae.
Import Qjj Qkh QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Lemma Yarx:
Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
Yx0 s dir(w2n tx) ->Ybx s msg ->w2n arr+128<=floor ->
exists hp parts records zones index,
let read:=fun b len=>Yea s hp dir parts records zones b len \/YV index b len in
Yo s hp /\w2n hp<=w2n Yy /\
YpX s dir(w2n tx)parts records zones index /\
YZ s bs tx msg fence first(fun b len=>owns b len \/read b len) /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.
Proof.
intros(Rt & Reg)Limit(Aa & Ak)Low.
destruct(YbH0 s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _
Reg Limit(N.le_refl _))
as(hp & parts & records & zones & old & fresh & index & Hp & Dir & Block & Tx & Rows & _ & Safe &
Name & _ & Start & Ready & Apart & _ & _ & Floor & _ & _ & (_ & Reads) & _).
destruct Rt as(h & os & fs & ws & H & Al & Max & BT & TF & FM & MF & FH & B & T & Bo & To & Warm & Group & ND & Bounds).
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(YuV s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(YuV s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>Yea s hp dir parts records zones b len \/YV index b len).
pose proof Dir as(_ & _ & _ & _ & _ & Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx).
{ intros b len[P|I];split.
- exact(N.le_trans _ _ _ Low(Yun s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(Yc1 s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj(ex_intro _ hp(conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k[Owner|Piece]Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+ destruct Piece as[P|Idx].
* destruct(Safe r Peer c k Seg)as(Cover & Records & Zones).
exact(YA7 s hp dir parts records zones c k Lists Cover Records Zones b len P).
* destruct(Apart c k b len(or_intror(or_intror(ex_intro _ r(conj Peer Seg))))Idx);unfold YS;auto.
+ pose proof(YH9 s msg ws Warm Aa Ak r Hot).
pose proof(YqX s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len[Owner|[P|I]].
+ exact(Bounds b len Owner).
+ exact(YmL s hp dir parts records zones Dir b len P).
+ destruct Ready as(Base & _ & Wide & Table);exact(YgU _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.

Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition Y11(x:state 64 F):=
exists hp parts records zones index,
let read:=fun b len=>Yea x hp dir parts records zones b len \/YV index b len in
Yo x hp /\w2n hp<=w2n Yy /\
YpX x dir(w2n tx)parts records zones index /\
YZ x bs tx msg fence first read /\
forall b len,read b len ->w2n arr+128<=w2n b /\w2n b+len<=w2n tx.




 


End Carried.
End QZs.

Module QmO.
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
Import alignment.
Import Qc4 QaA QfR QTB QbM Qas QiI QgC QT Qa2 QU QdJ QzN QuV QhX Qr3 Qj8 QQ QuG QakT Qac QaXc QbN6 QbSK QME QcU Qjo Qmy Qi8 QaR QN Qaq Qar Qad Qa4.
Import Qd2 QlH QF9.
Import Qgp Qbx QdU Qalx QlT QaG QjS QdI Qaz Qae.
Import Qjj Qkh QaD.
Import QbW Qcb QjG QZs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition YeO(s:state 64 F):=
exists hp parts records zones index,Yo s hp /\
YpX s dir ceiling parts records zones index /\
forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
owns b len /\lo<=w2n b /\w2n b+len<=ceiling.

Lemma Y21 s:YeO s ->Yx0 s dir ceiling.
Proof.
intros(hp & parts & records & zones & index & H & Seed & _).
exact(Yarv s dir ceiling parts records zones index Seed).
Qed.

Lemma Ym8 s t:Yl t=Yl s ->YeO s ->YeO t.
Proof.
intros E(hp & parts & records & zones & index & H & (h & Dir & Reads & Name & Ready) & Sub).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl t)hp);now rewrite E|split].
- exists h;split;[exact(Yty s t h dir parts records zones E Dir)|].
change(Y2S(Yl t)h dir parts records zones ceiling /\
FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv index)) /\
Yay(Yl t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(Yea(Yl s)hp dir parts records zones b len \/YV index b len).
now rewrite <-E.
Qed.

Lemma covered_step(s t:state 64 F)hp top parts records zones index:
YeO s ->
YpX s dir ceiling parts records zones index ->mapped s ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory t a=memory s a) ->
YeO t.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(n & Dir & Reads & Name & Ready)M H P Grow Dom Byte A I Keep.
assert(U:forall u,Yo s u ->u=hp)by(intros u Hu;unfold Yo in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;pose proof(U n(proj1 Dir))as ->.
assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ Live)
(YaO _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(Ya4X s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,Yea s hp dir ps common zs b len ->
Yea s hp dir ps rs zs b len /\Yea s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(YvN s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:YpX s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,Yea s hp dir ps common zs b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(YM6 s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len[Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len[Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(YvN s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.

Lemma YicN {F}(s:state 64 F)bs arr tx msg fence first dir owns:
YZ s bs tx msg fence first owns ->
YeO dir(w2n arr+128) (w2n tx)owns s ->
Y11 bs arr tx msg fence first dir s.
Proof.
intros R(hp & parts & records & zones & index & H & Frozen & Span).
pose proof R as(h & _ & _ & _ & Ptr & _ & Max & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj(Yd8 s bs tx msg fence first _ _ R _)_)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End QmO.

Module QZC.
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
Import alignment.
Import Qc4 QcH QbM QdJ Qjj QbW QoQ Qgp QmO QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnw.

Definition Yao6(s:S)ceiling(owns:word 64->N->Prop)b len:=
owns b len /\w2n b+len<=ceiling /\
forall ws item,YaA s ws item ->forall c k,YV item c k ->YS b len c k.

Lemma Yalg s ceiling owns:Yf9(Yao6 s ceiling owns)s.
Proof. intros ws item L b len(_ & _ & Clear);exact(Clear ws item L). Qed.

 
Theorem YatF s dir lo ceiling owns:
YeO dir lo ceiling owns s ->YI5 s dir ->
YeO dir lo ceiling(Yao6 s ceiling owns)s.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(hp & parts & records & zones & index & Dir & Name & Ready & Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,Yo s u ->u=hp)by(intros u Hu;unfold Yo in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;
assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ Live)
(YaO _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(Ya4X s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,Yea s hp dir ps common zs b len ->
Yea s hp dir ps rs zs b len /\Yea s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(YvN s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:YpX s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:Yea s hp dir ps rs zs b len \/YV index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own & Lo & End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End QZC.

Module QaZa.
Import Qnw.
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
Import alignment.
Import Qc4 QcH QbM QdJ Qjj QbW QoQ Qgp QmO QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QZC Qf3 QlH QQ Qbx QcX.

 
Lemma YhSZ(s t:S)dir hp top parts records zones index ws item:
YI5 s dir ->YaA s ws item ->YaA t ws item ->
YcF s hp dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
Yay s hp index ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory t a=memory s a) ->
YI5 t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(Yafo _ _ _ _ _ _ _ Dir(N.le_refl _))as Limit.
assert(Fz:YpX s dir(w2n hp)parts records zones index).
{ exists hp;auto. }
assert(Any:YeO dir 0(w2n hp) (fun _ _=>True)s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(YatF s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)
as(h & ps & rs & zs & ix & P & (m & D & L & N & R) & Span).
pose proof(proj1 D)as Q;unfold Yo in P,Q;rewrite P in Q;injection Q as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Yalg s(w2n hp) (fun _ _=>True)ws item Before b len(proj1(Span b len Piece))).
Qed.
End QaZa.

Module Q8z.
Import QqZ.
Import Qac.
Import Qnw.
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
Import alignment.
Import Qc4 QcH QbM QdJ Qjj QbW QoQ Qgp QmO QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QZC Qf3 QlH QQ Qbx QcX.

Import QaZa.
Import QLR.

Lemma YdkZ(s t:S)dir hp top parts records zones index ws item:
Ylq s dir ->YaA s ws item ->YaA t ws item ->
YcF s hp dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
Yay s hp index ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory t a=memory s a) ->
Ylq t dir.
Proof.
intros(Layout & Zones)Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(YhSZ s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(YlUG s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Q8z.

Module Qus.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN.
Import Qab Qew Qah QbM Qcy Qgp QiS QdJ Qad Qaq QQ Qac Qae Qul Qaf QjG QlH Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example loop_checks:
forallb(YaE YcoZ writer_family)(functions guestAst)=true /\
YjK[]Ycc=true /\YhO Ycc=true /\
excludes_site YlV Yl9 Ycc=true /\YcoZ Ycc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")YgW)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YgW YU=true /\
forallb(entry_ok(Yae false)YgW)(functions guestAst)=true /\
keeps_key(Yae false)YgW YU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ydzs {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YaG(w2n hp)(globals t).
Proof.
intros Code H Cap On Run.
destruct loop_checks as(Table & Marks & Pure & NoInit & Mark).
assert(NoReset:forall p z a,reached Ycc s p z ->YJ p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(YeF s On)as(w & Guard & NZ & Cl).
refine(Ym0 Ycc s(w2n hp)Code NoReset YcoZ Table Marks Pure _
Ycc t _ Mark).
- exists hp;exact(conj H(conj(N.le_refl _)Cap)).
- eapply reached_child;[apply reached_root|exact(while_next_run _ _ _ w None t Guard NZ Cl Run(or_introl eq_refl))].
Qed.

Lemma Yzy {F}(s t:state 64 F)dir ceiling:
Yl t=Yl s ->Yx0 s dir ceiling ->Yx0 t dir ceiling.
Proof.
intros E(hp & parts & records & zones & Dir & Reads).
exists hp,parts,records,zones;split.
- exact(Yty s t hp dir parts records zones E Dir).
- change(Y2S(Yl t)hp dir parts records zones ceiling);now rewrite E.
Qed.

Import QmO.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).

 
Definition YaBC:Prop:=
forall x y,QbE.driver_prefix s x ->live_history Live s x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live x ->Live y ->
YeO dir lo ceiling owns x ->
exists hp parts records zones index,Yo x hp /\w2n hp<=w2n Yy /\
YpX x dir ceiling parts records zones index /\
(forall b len,Yea x hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory y a=memory x a).

Theorem YAe:
mapped s ->YeO dir lo ceiling owns s ->YaBC ->
forall x,live_history Live s x ->Yal Yap x=true ->lower<clock x ->
YeO dir lo ceiling owns x.
Proof.
intros M Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Ym8 dir lo ceiling owns s(YcY s)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
specialize(IH On ltac:(lia)).
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)IH)
as(hp & parts & records & zones & index & H & Cap & Frozen & Keep).
pose proof(path_mapped _ _ _ _ M(Ycf s a Prefix))as Ma.
destruct(Ydzs a b hp(proj1 Ma)H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(covered_step dir lo ceiling owns a b hp top parts records zones index IH Frozen Ma H Pt Grow D B
(Yao _ _ C(YU,dec_clock a)(proj1 Ma)K _ _ Run)
(Yao _ _ I(YU,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End Prefix.
End Qus.

Module Qye.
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
Import alignment.
Import panLang.

Import QcH QbM Qew QjG Qah QdJ Qa1 Qbj Qc6 Qa5 QQ Qcy Qab QqZ Q8z Qgp Qmr Qlq QmO Qn2 Qus QHk QiS Qaq Qar QDz Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YbfT(s:S)dir area tx:
YdE s dir(YcO area tx) ->
YPh s dir tx(dimword 64).
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,(YFI zs(fun _ _=>YcO area tx)).
split;[exact(YaRa s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p & len & (Bound & _) & Lo & Hi)].
left;lia.
Qed.

Theorem YbH3(Live:S->Prop)head dir(tx:word 64)high lo owns:
mapped head ->YeO dir lo(w2n tx)owns head ->
YPh head dir tx(dimword 64) ->
YaBC Live head dir(w2n tx)high lo owns ->
forall x,live_history Live head x ->Yal Yap x=true ->high+1<clock x ->
YPh x dir tx(dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(Yty head(YcY head)h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(YAe Live head dir(w2n tx)high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M(Ycf head a Prefix))as Ma.
destruct(Ydzs a b hp(proj1 Ma)H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yf8n a b dir tx(dimword 64)hp top parts records zones(IH On ltac:(lia))
Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
refine(Yao(strlit "bal_accounts")YgW _(YU,dec_clock a)(proj1 Ma)_ _ _ Run);
vm_compute;reflexivity.
Qed.

Definition Yo1(s:S)dir(tx:word 64) :=
Yx0 s dir(w2n tx) /\YPh s dir tx(dimword 64).

Lemma Yi5A(s t:S)dir hp top parts records zones index ws item(tx:word 64):
YPh s dir tx(dimword 64) ->
YpX s dir(w2n tx)parts records zones index ->
Ylq s dir ->YaA s ws item ->YaA t ws item ->
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,Yea s hp dir parts records zones b len \/YV index b len ->
forall a,YA b len a ->memory t a=memory s a) ->
Ylq t dir /\Yo1 t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h & Dir & _ & Name & Ready).
pose proof(proj1 Dir)as Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
split;[exact(YdkZ s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(Yarv t dir(w2n tx)parts records zones index
(YM6 s t dir(w2n tx)parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(Yf8n s t dir tx(dimword 64)hp top parts records zones Gap Dir M Dom Byte Pt Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qye.

Module QcMs.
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
Import Parameters.
Import QaB Qci QY QT Qb1 QU QeO QfF QzF QZ QbF Qap Qm3 QaE QaM QQ QaQ Qbq Qcf QeG Qac Qag Qcl QhL QN QAA QwQ QhH Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma YiEG {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
Yj t ev offset=Yj s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[112;168;176] ->Y9F t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(YaPj s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma Yc1V {F}(s t:state 64 F)ev:Yx t=Yx s ->Yj t ev offset=Yj s ev offset.
Proof. intro E;unfold Yj;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem YeVh {F}(s t:state 64 F)ev rec ret:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->YjC s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t ev offset=Yj s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:Yj before ev offset=Yj s ev offset /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(Yc1V s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)(YadW s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YhF s st ev rec Same Live)as(V & R & B & P).
pose proof(YiEG st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YUx st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(Yc1V u before ev(f_equal(@Yx F)Res)),Height;exact(Yc1V s st ev Same)|change(FLOOKUP(globals(Yl before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(Yc1V last t ev End),<-H.
destruct(YIT _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold Yj;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yg8O {F}(s u:state 64 F)ev rec:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ylj "frame_start")Ycq u prepared s ->Yj u ev offset=Yj s ev offset.
Proof.
intros C Fr Gap R Path;destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
assert(Max:offset<=176)by lia.
destruct(YSD s last rec C R Snap)as(_ & Keep);rewrite(Yc1V last u ev(eq_sym Same));unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End QcMs.

Module QaXd.
Import QqJ Qi4 Qar.
Import QaPv QdM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJZ Qb2 QbR Qas QT QU Qb7 Qej Qai QaDL Qaf QagQ QJ Qqh Qcx Qft Qaa QN QG QUZ Qa4C Qad QU5 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
End QaXd.

Module QccB.
Import QbHz Qa16 QaPw.
Import QdM QaY8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QaA QgD QbT QbR QCy Qas QY QT Qah Qkj QU QPB Qm7 Qy7 Qce Q57 Qan QZ Qap QkV Qaj QaI QQ Qage Qa6 Qcs QsQ Qab Qai Qbq Qjn QfU QJ QaW Qac QaPw QclK QcP Qaa QN Qaq QiN QG Qaz QaO6 Qa8f Qbm Qbl QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq false rv,t) ->lower<=clock t ->
(forall ptr,Yj s msg 24=Word ptr ->aligned 3 ptr /\w2n YF<=w2n ptr /\
forall nib,FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yau s ->Yau t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq false rv,end_))in R.
destruct(YEp false YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:YfN ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yzl s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(YDr input ctxt s0 k out YaF s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)YaD=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yl ent))YaD=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(Ya4Y input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yb8 s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(YbfF input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yb8 s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YbzX input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yau t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Ycb s ent ef bs tx
(YdM s s ent bs tx(eq_trans En Same)(Yja s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YaBD ent bs pl rows n bo arr tx log buf ptr
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front
(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear
(YdM sys s ent bs tx(eq_trans En Same)Seed)
(proj1(Yb8 s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yl ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit)Cover Message _
(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)
(Yzl ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)
_ FinalTables(Yb8 ef post Frame Held)Tail).
all: assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a)
by(intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbN _ _ _ _ Next).
- unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QccB.

Module QdHn.
Import QbHz Qa16 QaPw.
Import QdM QaY8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QaA QgD QbT QbR QCy Qas QY QT Qah Qkj QU QPB Qm7 Qy7 Qce Q57 Qan QZ Qap QkV Qaj QaI QQ Qage Qa6 Qcs QsQ Qab Qai Qbq Qjn QfU QJ QaW Qac QaPw QclK QcP Qaa QN Qaq QiN QG Qaz QaO6 Qa8f Qbm Qbl QcC Qsw.
Import QccB Qc6Z Qccn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
 
Theorem Yi4Y input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(YaF,s))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq false rv,t) ->lower<=clock t ->
(forall ptr,Yj s msg 24=Word ptr ->aligned 3 ptr /\w2n YF<=w2n ptr /\
forall nib,FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yau s ->Yau t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq false rv,end_))in R.
destruct(YEp false YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:YfN ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yzl s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(YDr input ctxt s0 k out YaF s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)YaD=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yl ent))YaD=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(Ya4Y input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yb8 s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(YbfF input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P(Yb8 s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YhfM input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yau t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Ycb s ent ef bs tx
(YdM s s ent bs tx(eq_trans En Same)(Yja s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out(Yn _ _ _ _ _ _ Site Visit)
(YaBD ent bs pl rows n bo arr tx log buf ptr
(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi)
(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front
(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear
(YdM sys s ent bs tx(eq_trans En Same)Seed)
(proj1(Yb8 s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yl ent)x=memory s x);now rewrite En,Same. }
refine(Yi6H input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit)Cover Message _
(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)
(Yzl ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)
_ FinalTables(Yb8 ef post Frame Held)Tail).
all: assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a)
by(intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbN _ _ _ _ Next).
- unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QdHn.

Module QclZ.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import words.
Import Q98 QawT.
Import QjB Qci QjN Qkj Qbg QAf QVs Qfc Qcn Qae.
Import QaF Qak QaJ QaH Qay QhJ Q3v QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.

Import Q2l QzA Qaxw Qavg Qau3.
Import QlV Qh0 Qr2 Q8w Qcc QaD Qcy QgK Qi0 Qax9 QcY QaaO QcX.
Import Qbs QhG Qe4 Qax8 QaxA.
Import Qva QbPJ Qmr QH5 QbKq QaNT Qa20 Qbph QaVx QcLR.
Import QbM Qb1 Qad4 QbF QjD Qbq QbN4 Qbo QVx.
Import QlT.
Import Q4F Qaq.
Import QaR QTD.
Import QbX QCy QagH Qan QaE QaI Qa6 QmN Qbt QbCN QcP Qrk QbJ Qsw.
Import QcwL QccA QeW Qaz Qapv QcwM QaFA QbXi QaB QkO Qcx QdU QaM Qabe.
Import QaAF QalI Qaj1 Qye QcU Qb4e.
Import QhH QaJZ Qage.
Import Qcj QbA QcMs Qbm9 Q4B Qbna QcbH Qapd Qctt QbK QZd Qbh.
Import QbHz QqJ Qi4.
Import QdM QBr Qy0 Qk2 Qar Qad.
Import QaA QgD Qadd Qb2 QbR Qas QY QT QU Qb7 Qau QbC QZ QkV Qaj Qej Qbxu QNI QFx QQ QaQ Qyu Qab Qai QfU Qa0X Qaf QagQ QJ QaW Qa5n Qac Qag Qqh QaXd Qft Qaa QN QiN QG QUZ Qa1Q Qbm8 Qa4C Qbl QU5 QcC.
Import Qap Qcf Qcaj QeG QcO Qam Qav Qcl Qcs QccB QdHn Qccz Qb4K.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yke0 input ctxt s0 k out sys s post lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg4 s msg te ->
YfK s msg bs ->Yc8 s child msg ->Yaj s msg 152 first ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YnB s bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) ->
(forall ptr,Yj s msg 24=panSem.Word ptr ->aligned 3 ptr /\w2n YF<=w2n ptr /\
forall nib,FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
Yau s ->Yau post.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan Geometry Live.
pose proof(Yn _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yax s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YC QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yx post=Yx finish ->
Yau finish ->Yau post).
{ intros finish Domain Byte Eq L;destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
exact(YGe finish post Eq ltac:(now rewrite Dp,Domain)ltac:(now rewrite Bp,Byte)L). }
destruct(YaQ YI preparation s)as(work & W).
destruct(YCh s post work(proj1 Ms)Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data Live).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(Yca depth child 112 Md Record);[lia|reflexivity]).
destruct(YO5 false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(YaXE s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(YcO area tx)owns Cover Ms Group Scan Fr ltac:(now rewrite G)ltac:(now rewrite G))as(Own & Bound).
assert(Slot1:Yaj dispatch msg 152 first)
by(destruct Slot0 as(Dm & Cm);split;[now rewrite D1|unfold Yj in *;now rewrite Dt]).
assert(Args:YfK dispatch msg bs)by(unfold YfK,Yj in *;now rewrite Dt).
assert(Handle:Yc8 dispatch child msg)by(unfold Yc8,Yj in *;now rewrite G,Dt).
assert(Slot:Yaj dispatch child 112 msg)
by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Mc);apply(Yca dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Yf0 dispatch(child+n2w 168)%w).
{ apply(Yue start s depth dispatch lower child _ M
(Yad _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaF,dispatch)))).
{ pose proof(YaN _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:Yj dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
assert(Before:YfN dispatch bs pl rows n bo arr tx log buf cell dir floor(w2n fence)).
{ destruct(YbM7 dispatch bs pl rows n bo arr tx log buf cell dir floor _ Bound)
as(h1 & p1 & r1 & z1 & X1 & A1 & A2 & A3 & A4 & A5 & Rd & Ix).
exists h1,p1,r1,z1;do 6(split;[assumption|]);split.
- intros b k0 Q;pose proof(Rd b k0 Q);lia.
- intros it N1 R1 b k0 Q;pose proof(Ix it N1 R1 b k0 Q);lia. }
assert(DataD:Yx dispatch=Yx s)by(unfold Yx;now rewrite Dt,G).
destruct(Yi4Y input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out(Yn _ _ _ _ _ _ Sub Site)Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Before Slot1 Prior Saved Eval EndCut
ltac:(intros ptr Rd;unfold Yj in Rd;rewrite Dt in Rd;rewrite G;exact(Geometry ptr Rd))
(YGe s dispatch DataD D1 Byte Live))as(Le & _).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ Le).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal Yx End:Yx(Yl finish)=Yx(Yl ended)).
Qed.

 
Theorem Yljz(x y head:state 64 HostMemory.HostMemory)child rec:
mapped x ->YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya0 x child rec ->YjC x child ->
evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->
Yce head /\YD head child /\
(forall i,i=16 \/i=112 \/i=168 \/i=176 ->Yj head child i=Yj x child i).
Proof.
intros Mx Fr Bottom Gap St Quiet Call Head.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Me:mapped en)by exact Mx.
pose proof(Yb7v en z child rec ret Me Fr Gap St Quiet Body)as Sz.
assert(Eq:Yx head=Yx z).
{ change(Yx(Yl head)=Yx z);rewrite Head,Ey;reflexivity. }
pose proof(YhF z head child rec Eq Sz)as Sh.
split;[exists child,rec;exact(conj Fr(conj Bottom(conj Gap Sh)))|split;[exact(proj1 Sh)|]].
intros i Slot;transitivity(Yj z child i);[unfold Yj;now rewrite(f_equal fst Eq:memory head=memory z)|].
change(Yj x child i)with(Yj en child i).
destruct Slot as[->|Slot];[exact(YdOA en z child rec ret Me Fr Gap St Quiet Body)|].
exact(YeVh i Slot en z child rec ret Me Fr Gap St Quiet Body).
Qed.
End QclZ.

Module Qbl7.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Import QaAK QVj QUz QeO.
Import Qa7V.
Import Qa3Y QdB QPi QaNg.
Import Qbtx Qcv.
Import option.
Import QaUW QaaY.
Import QaYp QaeZ Qdz QmE.
Import Qbbz Qg1 QhI Qag Qcv.
Import QcUl QbbA Qa6n QaVM.
Import QaK.
Import QwQ QeO.
Import Qa3Y.
Import Qiy.

Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import Qcl QaX QdW QAA Qlo Q9k Qbtx QeG.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YgV0(x:panSem.v 64):Some(panSem.Return x)<>Some(TimeOut:panSem.result 64).
Proof. discriminate. Qed.

 
Lemma Ye37 {F}(p:prog 64)(a b u v:state 64 F)x y:
b=set_clock(clock b)a ->
evaluate(p,a)=(Some(panSem.Return x),u) ->evaluate(p,b)=(Some(panSem.Return y),v) ->
x=y /\Yl u=Yl v /\locals u=locals v.
Proof.
intros Eq A B.
pose proof(evaluate_add_clock_eq p a(Some(panSem.Return x))u(clock b) (conj A(YgV0 x)))as A1.
pose proof(evaluate_add_clock_eq p b(Some(panSem.Return y))v(clock a) (conj B(YgV0 y)))as B1.
assert(Same:set_clock(clock b+clock a)b=set_clock(clock a+clock b)a)
by(rewrite Eq at 2;rewrite N.add_comm;destruct a;reflexivity).
rewrite Same,A1 in B1.
pose proof(f_equal fst B1)as Ex;pose proof(f_equal snd B1)as Est;cbn[fst snd]in Ex,Est;clear B1.
split;[injection Ex as Ex;exact Ex|].
split;[exact(f_equal Yl Est)|exact(f_equal(@locals _ _)Est)].
Qed.

Lemma YkXV {F}(s t:state 64 F)ls:
Yl t=Yl s ->
set_locals ls(dec_clock t)=set_clock(clock(set_locals ls(dec_clock t)))(set_locals ls(dec_clock s)).
Proof. intro E;destruct s,t;cbn in E |- *;injection E;intros;subst;reflexivity. Qed.

Definition index_tail:prog 64:=match Yh guestFn_precompile_index with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Definition Ydz9:prog 64:=match index_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition YezB:prog 64:=match Ydz9 with Dec _ _ _(Dec _ _ _ p)=>p|_=>panLang.Skip end.

Lemma YezC {F}(s u:state 64 F)x:
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->
(FLOOKUP(locals s)(strlit "z")=Some(ValWord(n2w 0)) /\x=ValWord(n2w 0)) \/
(FLOOKUP(locals s)(strlit "z")<>Some(ValWord(n2w 0)) /\evaluate(Ydz9,s)=(Some(panSem.Return x),u)).
Proof.
intro E;change index_tail with(Seq(If(Cmp Equal(Var Local(strlit "z"))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)Ydz9)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "z"))as[[[w]| | ]|]eqn:Z;try discriminate E.
cbn[word_cmp ValWord]in E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- left;split;[reflexivity|].
assert(T:bool_decide(n2w 0=n2w 0:>word 64)=true)by(apply bool_decide_spec;reflexivity).
rewrite T in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[|discriminate E].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;injection Q as <-;reflexivity.
- right;split;[intro Q;injection Q as Q;exact(Nz Q)|].
assert(T:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;exact E.
Qed.

Ltac index_step Hi Lo A:=
match type of A with
|context[evaluate(_,_)]=>first[rewrite fix_clock_evaluate in A|rewrite evaluate_eqn in A];cbn[evaluate_body eval extra.OPT_MMAP fst]in A
|context[FLOOKUP(locals _)(strlit "hi")]=>rewrite Hi in A;cbn[ValWord word_cmp negb fst]in A
|context[FLOOKUP(locals _)(strlit "lo")]=>rewrite Lo in A;cbn[ValWord word_cmp negb fst]in A
|context[bool_decide ?P]=>first
[match goal with Q:bool_decide P=_|-_=>rewrite Q in A end
|let Q:=fresh "Q" in destruct(bool_decide P)eqn:Q in A];cbn[negb fst]in A
|context[N.leb ?m ?n]=>let Q:=fresh "Q" in destruct(N.leb m n)eqn:Q in A;cbn[fst]in A
|context[option.OPTION_BIND]=>cbn[option.OPTION_BIND option.OPTION_MAP list.EVERY List.map List.fold_right wordLang.word_op Basics.compose ValWord andb]in A
end.
 
Lemma Yi8x {F}(s t u v:state 64 F)hi lo x y:
FLOOKUP(locals s)(strlit "hi")=Some hi ->FLOOKUP(locals s)(strlit "lo")=Some lo ->
FLOOKUP(locals t)(strlit "hi")=Some hi ->FLOOKUP(locals t)(strlit "lo")=Some lo ->
evaluate(YezB,s)=(Some(panSem.Return x),u) ->evaluate(YezB,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Hs Ls Ht Lt Rs Rt.
cbv[YezB Ydz9 index_tail Yh guestFn_precompile_index body]in Rs,Rt.
pose proof(f_equal fst Rs)as A;pose proof(f_equal fst Rt)as B;clear Rs Rt.
destruct hi as[[hi]| | ];[|repeat index_step Hs Ls A;discriminate A ..].
destruct lo as[[lo]| | ].
all:repeat index_step Hs Ls A;try discriminate A.
all:repeat index_step Ht Lt B;try discriminate B.
all:cbv[ValWord]in A,B;try congruence.
Qed.

Lemma Yi85 {F}(s t u v:state 64 F)addr z x y:
Yl t=Yl s ->
Ya s(strlit "addr")addr ->Ya t(strlit "addr")addr ->
FLOOKUP(locals s)(strlit "z")=Some z ->FLOOKUP(locals t)(strlit "z")=Some z ->
evaluate(index_tail,s)=(Some(panSem.Return x),u) ->evaluate(index_tail,t)=(Some(panSem.Return y),v) ->x=y.
Proof.
intros Eq As At Zs Zt Rs Rt.
assert(Me:memory t=memory s)by exact(f_equal(@memory _ _)Eq).
assert(Md:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs _ _)Eq).
assert(Mb:be t=be s)by exact(f_equal(@be _ _)Eq).
unfold Ya in As,At.
cbv[index_tail Yh guestFn_precompile_index body]in Rs,Rt.
 
assert(ByteSame:forall c(s1 t1:state 64 F),Yl s1=Yl s ->Yl t1=Yl s ->
FLOOKUP(locals s1)(strlit "addr")=Some(ValWord addr) ->FLOOKUP(locals t1)(strlit "addr")=Some(ValWord addr) ->
eval t1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))=eval s1(LoadByte(Op asm.Add[Var Local(strlit "addr");panLang.Const c]))).
{ intros c s1 t1 E1 E2 L1 L2;cbn[eval extra.OPT_MMAP];rewrite L1,L2.
rewrite(eq_trans(f_equal(@memory _ _)E2)(eq_sym(f_equal(@memory _ _)E1)):memory t1=memory s1),
(eq_trans(f_equal(@memaddrs _ _)E2)(eq_sym(f_equal(@memaddrs _ _)E1)):memaddrs t1=memaddrs s1),
(eq_trans(f_equal(@be _ _)E2)(eq_sym(f_equal(@be _ _)E1)):be t1=be s1);reflexivity. }
destruct(YezC s u x Rs)as[(Z0 & ->)|(Nz & Rs1)].
{ destruct(YezC t v y Rt)as[(_ & ->)|(Nz & _)];[reflexivity|].
exfalso;apply Nz;rewrite Zt,<-Zs;exact Z0. }
destruct(YezC t v y Rt)as[(Z0 & _)|(_ & Rt1)].
{ exfalso;apply Nz;rewrite Zs,<-Zt;exact Z0. }
destruct(returned_decl _ _ _ _ _ _ _ Rs1)as(hi & us & Hs & Rs2 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt1)as(hi' & ut & Ht & Rt2 & _).
rewrite(ByteSame _ s t eq_refl Eq As At),Hs in Ht;injection Ht as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rs2)as(lo & ws & Ls & Rs3 & _).
destruct(returned_decl _ _ _ _ _ _ _ Rt2)as(lo' & wt & Lt & Rt3 & _).
rewrite(ByteSame _(set_var(strlit "hi")hi s)(set_var(strlit "hi")hi t)eq_refl Eq
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact As)
ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact At)),Ls in Lt;injection Lt as <-.
refine(Yi8x _ _ _ _ hi lo x y _ _ _ _ Rs3 Rt3);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

 
Theorem YiQn {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s /\code entry=Yi /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yx before=Yx z /\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\Yl handler=Yl z /\code handler=Yi /\evaluate(Y6L,handler)=(None,before))) /\
evaluate(Y9g,before)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] => destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[assumption|split;[reflexivity|cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y6L in B2 end.
destruct(evaluate(Y6L,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _(Yih Y6L eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.

 
Lemma YlT8 {F}(s en u:state 64 F)addr:
Yl en=Yl s ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_precompile_index,en)=(Some(panSem.Return(ValWord(n2w 0))),u) ->YPk s addr.
Proof.
intros Eq A Run entry last rv Eq1 A1 Run1.
pose proof(eq_trans Eq1(eq_sym Eq):Yl entry=Yl en)as Same.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ _ eq_refl))Run)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ _ eq_refl))Run1)
as(args1 & pc1 & ls1 & sh1 & ret1 & w1 & fin1 & Args1 & Look1 & Call1 & Tail1 & _).
unfold Ya in A,A1.
cbn[extra.OPT_MMAP eval]in Args,Args1;rewrite A in Args;rewrite A1 in Args1.
cbn in Args,Args1;injection Args as <-;injection Args1 as <-.
assert(Ce:code entry=code en)by exact(f_equal(@code _ _)Same).
rewrite Ce,Look in Look1;injection Look1 as <- <- <-.
destruct(Ye37 pc _ _ _ _ _ _(YkXV en entry ls Same)Call Call1)as(<- & Post & _).
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals en)w))=(Some(panSem.Return(ValWord(n2w 0))),fin))in Tail.
change(evaluate(index_tail,set_var(strlit "z")ret(set_locals(locals entry)w1))=(Some(panSem.Return rv),fin1))in Tail1.
symmetry;refine(Yi85 _ _ _ _ addr ret _ _ _ _ _ _ _ Tail Tail1).
- exact(eq_sym Post).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A1.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

 
Lemma YjyZ {F}(s t:state 64 F)addr r:
mapped s ->Ya s(strlit "ca")addr ->evaluate(Yagy,s)=(r,t) ->
r=None \/r=Some(panSem.Return(ValWord(n2w 0))) ->YPk s addr.
Proof.
intros M Ca E Ok;unfold Ya in Ca.
destruct(YOC _ _ _ _ _ _ _ _(match Ok with or_introl A=>or_introl A|or_intror B=>or_intror(ex_intro _ _ B)end)E)
as(args & pc & ls & sh & ret & w & fin & Args & Look & Call & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ca in Args;cbn in Args;injection Args as <-.
pose proof Look as Body;unfold lookup_code in Look;rewrite(proj1 M),Ycpg in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(evaluate(Yc8C,set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(panLang.Const(n2w 0)))(Seq Yclm(panLang.Return(panLang.Const(n2w 1))))panLang.Skip,
set_var(strlit "pi")ret(set_locals(locals s)w))=(r,fin))in Tail.
assert(Pi:FLOOKUP(locals(set_var(strlit "pi")ret(set_locals(locals s)w)))(strlit "pi")=Some ret)
by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=set_var(strlit "pi")ret(set_locals(locals s)w))in *.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Pi in Tail.
destruct ret as[[pi]| | ];try solve[injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad].
cbn[word_cmp ValWord]in Tail.
destruct(classical_dec(pi=n2w 0))as[->|Nz].
- refine(YlT8 s _ w addr _ _ Call);[reflexivity|].
exact eq_refl.
- exfalso.
assert(T:bool_decide(pi=n2w 0)=false)by(destruct(bool_decide(pi=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
rewrite T in Tail;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in Tail;cbn iota in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Yclm,next))as[[o|]q]eqn:Arm in Tail.
+ injection Tail as <- _;destruct Ok as[Bad|Bad];[discriminate Bad|injection Bad as ->].
exact(Yih Yclm eq_refl _ _ _ Arm).
+ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;injection Tail as <- _;destruct Ok as[Bad|Bad];discriminate Bad.
Qed.

Lemma Yixc {F}(s t:state 64 F)msg addr:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
evaluate(YjT,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->addr=n2w 0 \/YPk s addr.
Proof.
intros M Msg Ca E;destruct(classical_dec(addr=n2w 0))as[->|Nz];[now left|right].
pose proof(Ybc s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[YjT prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Ya44 s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;discriminate E. }
pose proof(YNt s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with YaIm in E;rewrite(evaluate_eqn(Seq a YaIm))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Yagy in E end.
destruct(evaluate(Yagy,entry))as[o u]eqn:P in E.
change(YPk entry addr).
refine(YjyZ entry u addr o M eq_refl P _).
destruct o as[o|];[right|now left].
pose proof(f_equal fst E)as Q;cbn[fst]in Q;exact Q.
Qed.

 
Theorem YjRL {F}(x y:state 64 F)child msg:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->
Yj x child 112=panSem.Word msg ->Yj x msg 136=panSem.Word(n2w 0) ->
evaluate(start_call,x)=(None,y) ->~YpH y ->YjC x child.
Proof.
intros Mx Ev Link Zero Call Open.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
assert(OpenZ:~YpH z)by(intro Dz;apply Open;exact(YbqN z y(f_equal(@Yx _)(f_equal Yl Ey))Dz)).
destruct(YiQn _ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yi)Body)
as(en & w & before & last & Same & Ce & Path & Tail & End).
destruct(YhaE _ _ _ Tail)as[Dl|(Done0 & Ml)].
{ exfalso;apply OpenZ;exact(YbqN last z End Dl). }
assert(OpenB:~YpH before)by(intro Db;apply OpenZ;exact(YbqN before z(eq_trans End Ml)Db)).
destruct Path as[(v & Pro & Mb & Dv)|(exn & handler & _ & Err & _ & Ch & Catch)].
2:{ exfalso;apply OpenB.
destruct(Yg9 handler before exn Ch Err Catch)as(err & l & u & rv & _ & _ & Hand & Res).
exact(YbqN u before(f_equal(@Yx F)Res)(Yhbd u(Ydui _ _ _ Hand))). }
unfold Ya in Done0;rewrite Dv in Done0;injection Done0 as ->.
assert(Se:Yl en=Yl x)by exact Same.
assert(Me:memory en=memory x)by exact(f_equal(@memory _ _)Se).
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Se).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(rewrite Ge;exact Ev).
assert(P:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite Me;exact Link).
destruct(Yaor en w child msg _ V P Pro ltac:(discriminate))as(D & A).
assert(T:Yj en msg 136=panSem.Word(n2w 0))by(unfold Yj;rewrite Me;exact Zero).
destruct(YeNi en w child msg _ V D P A T Pro)as(q & Dispatch & _).
destruct(Yj x msg 104)as[addr]eqn:Ca.
exists msg,addr;split;[exact Link|split;[exact Zero|split;[exact Ca|]]].
assert(Map:mapped(YBV en msg))by(change(mapped(Yl en));rewrite Se;exact Mx).
assert(Z:Yj(YBV en msg)msg 104=panSem.Word addr)by(change(memory en(msg+n2w 104)%w=panSem.Word addr);rewrite Me;exact Ca).
destruct(Yixc _ _ msg addr Map eq_refl Z Dispatch)as[->|Miss];[now left|right;left].
intros e l rv Fe Ae Re;exact(Miss e l rv(eq_trans Fe(eq_sym Se))Ae Re).
Qed.
End Qbl7.

Module QXr.
Import Qc4 QeH Qah Qb1 QbF Qba QjD QbK Qage Qbq QbN4 QaaO Qccl.
Import Qva Qlq Qmr QaNT Qa20 Qbph QlT Qaci Qa4x QcP QclG Qb4K QclI.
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
Import Parameters.
Import Qba Qbk Qfz QG QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import extra.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import QadT Q9k QZ QaJ QaF Qak Qa4x QbAq QhJ QY3 Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Q8w Qas QY Qcc QaE QaD Qa6 Qcy Qai QeG QgK Qi0 Qax9 QcP QcY QaaO Qaq Qar QcX.
Import Qbs QQ QhG Qe4 Qax8 QaxA.
Import Qac QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import Q2E Qazs QVx.
Import QadT Q9k QZ QaJ QaF Qak QbAq QhJ QY3 Q36 QQZ.
Import Qb2 Qcj Qaep Qap Qa4x QcO Qcf QcC Qadd QaJZ Qad4 Qg6 QM3 Qbxu Qbit Qa1Q Qage Qccn QclW Qccz QclZ.
Import Qlo Qbl7.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Yalz(start sys:state 64 HostMemory.HostMemory):=
exists bo arr pl rows n bs cell,YbO sys bo arr pl rows n bs cell /\YdZ start sys bs arr /\
w2n bs+80<=w2n(YE bs) /\w2n cell+8<=w2n bs /\
(forall b pl0,reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl0 ->pl0=pl).

 
Theorem YepU {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start Yavm en ->
exists x y,reached QG.entry_call start Ycq x /\evaluate(start_call,x)=(None,y) /\
Yl en=Yl y /\clock en<=clock x /\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(Ygb _ _ _ D P QG.entry_call start en Yavm Code eq_refl eq_refl R eq_refl)as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
unfold YclA in N;apply bool_decide_spec in N;subst f.
assert(I:YcUO p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(Ygb _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply YcOZ in T;subst q.
assert(S:u=v).
{ unfold YDi in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygb _ _ _ D2 P2 QG.entry_call start v YDi Code eq_refl eq_refl Prev eq_refl)as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply Ybzv in T;subst q;unfold Ycq in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
change(clock v-1<=clock x /\clock v-1<=clock v);lia.
Qed.

Theorem Yiyo {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start Yavm en ->
exists x y,reached QG.entry_call start Ycq x /\evaluate(start_call,x)=(None,y) /\
Yl en=Yl y /\clock en<=clock x.
Proof.
intros Code R;destruct(YepU start en Code R)as(x & y & A & B & E & T & _).
exists x,y;exact(conj A(conj B(conj E T))).
Qed.

 
Definition YfcQ(p head:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell msg fence first area:=
exists dir floor packet stop,
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n(YE bs)+64<=w2n arr+128 /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YaR head bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
YnB head bs pl rows n bo arr tx log buf cell dir floor(YcO area tx) /\YIW p head tx.

Lemma Yhln(s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
YbO s bo arr pl rows n bs cell ->YhR s(YcO(fun _ _=>True)).
Proof.
intros Cat hp dir Ptr Name;destruct(YcoI s bo arr pl rows n bs cell Cat hp dir Ptr Name)as(h & ps & rs & zs & D & Read & Idx & Lists).
assert(Ext:forall p k,YOb hp p k ->YcO(fun _ _=>True)hp p k)by(intros b k H;split;[exact H|exact Logic.I]).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros b k J;exact(Ext b k(Read b k J)).
- intros ix N R b k J;exact(Ext b k(Idx ix N R b k J)).
- intros ad J k;exact(YCT s _ _ ad _ _ Ext(Lists ad J k)).
Qed.

 
 
Definition Yhfz(start sys head:state 64 HostMemory.HostMemory)child msg bs:=
Yce head /\YD head child /\Yj head child 112=Word msg /\Yj head child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\Yj head msg 32=Word ptr) /\Ybf head child msg /\
(YcB sys bs ->
(exists b pl0,reached QG.entry_call start YaW b /\Ya b(strlit "pl")pl0) ->Yau head).
Definition YhfA(start sys p head:state 64 HostMemory.HostMemory)child msg:=
exists bo arr pl rows n bs cell tx log buf fence first world item te tab ak,
let owns:=Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
YbO sys bo arr pl rows n bs cell /\
(forall b pl0,reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl0 ->pl0=pl) /\
Yah bs tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
YaSa p msg bs te tab ak /\opened_child_layout p child /\Yj p child 112=Word msg /\
Ybf p child msg /\
Yba start world /\YaA sys world item /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\YsB bs tx msg item /\
YaR head bs tx msg fence first owns /\YbR head tx world item /\Yb7 head world bs /\
Ybx head msg /\
(forall area,YhR sys(YcO area) ->YfcQ p head bs pl rows n bo arr tx log buf cell msg fence first area) /\
Yhfz start sys head child msg bs /\
exists address,YFl head tx log address /\
(YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head)((ev,rec)::tail)).

 
Theorem YltC input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->lower<=clock head ->
exists x y p child msg,reached QG.entry_call start Ycq x /\evaluate(start_call,x)=(None,y) /\
Yl head=Yl y /\reached QG.entry_call start Yax p /\lower<=clock x /\lower<=clock y /\
(Yajd start x p msg \/
Yaoe start x p msg \/
(exists sys sc,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 sc /\Ya sc(strlit "m")msg /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax p /\lower<=clock sys /\
(Yalz start sys ->~YpH head ->YD x child /\YjC x child /\
YhfA start sys p head child msg))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YepU start head(proj1 M)At)as(x & y & Rx & Run & Eq & Tx & Ty).
destruct(Yc2d input ctxt s0 k x lower D U P Rx)
as(p & s & o & child & t & msg & Rp & Prep & Txs & (z & Store & Same & (snap & Snap)) & Ro & Msg & Ep & Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc & Rc & Mc & Tpc & ScP & Lay)]];[now left|now(right;left)|right;right].
destruct(YdAX input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys & ready & Rs & Rr & Fr & _).
pose proof(Yn _ _ _ _ _ _ Rr(Yd3 _ _ _ _ _ Fr))as Rsc.
pose proof(Yn _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(YaH _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo & arr & pl & rows & n & bs & cell & Cat & Cache & Lo & CellFit & Paid)Open.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)
as(fence & first & te & tab & ak & Facts & TabLow & TabGap & Layout & _ & Link & Handle & Links & tx & log & buf & EndTx & J & KB &
world & item & Work & Origin & Cached & Pl & Gap & Group & Gaps & Prefix & KeepP & To24 & Packet & FirstEq & TsSc & Rollback & LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab0 & _ & _ & _ & _ & Eq0 & End & _).
unfold Yj in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low).
destruct(YkeV input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)
D Rs Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts)))))Handle Group(conj Lo EndTx)ltac:(lia)Bs Work Cached Pl
(fun b len Seg=>proj1(Gap b len Seg))
(Prefix(n2w 0)ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as(Own & Cx & Px).
assert(U1:YC QG.entry_call start(lower+1))
by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(ActiveQuiet:YD x child /\YjC x child).
{ destruct(YabL start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(YeSB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target & Name & TLow & THigh & Field & Word).
destruct(YdMX input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first
D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)
as(Ks & Flag & Choice & Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec & Ev & rec & Cur & RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yaxq input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & Top).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(YOm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YOm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
destruct(YbE _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Gs).
pose proof Rec as(_ & RTop & _);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in *.
split;[unfold YD;rewrite Gs,Gz;exact KeyEv|].
apply(YjRL x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(Yj s child 112);[|exact Ks].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yj s msg 136);[|exact Flag].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(YbqN y head _ Dy);change(Yx(Yl head)=Yx y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active & Quiet);split;[exact Active|split;[exact Quiet|]].
destruct(Ykni input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf msg fence first world item
D U1 P1 Rx ltac:(lia)Active Own Quiet Px Cx Run Eq Base(conj Lo EndTx)Gaps
(fun b len Seg=>proj1(proj2(Gap b len Seg))))as(Gh & Ch & Ph & Storage).
pose proof Group as(hpG & ? & ? & ? & HpG & _ & MaxG & BTG & TFG & FMG & MFG & FHG & _).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(YljA input ctxt s0 k lower x y head child D U1 P1 Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
assert(StoreLow:forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
{ assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yaxq input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec & Cur & Bottom & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(YOm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
destruct(YbE _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|intro Bad;subst a;rewrite Yq in L by lia;lia]. }
assert(WarmHead:Ybx head msg).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
destruct(YcGf p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(Yd9M p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ak Group S160 E2)as(h2 & a2 & H2 & Tz & A2).
destruct(YdM1 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h1 a1
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Ta ltac:(rewrite A1;exact S152)H1(fun _=>Small)Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep1 & _).
destruct(YdM1 160(or_intror eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first h2 a2
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Tz ltac:(rewrite A2;exact S160)H2 ltac:(intros F;discriminate F)Prep)
as(_ & _ & _ & _ & _ & _ & _ & Keep2 & _).
rewrite A1 in Keep1;rewrite A2 in Keep2.
assert(Cell:forall i,i<=168 ->memory head(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=scratchStart)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MaxG;lia);lia).
rewrite HeadLow,StoreLow by exact B;reflexivity. }
unfold Ybx,Y8;rewrite !Cell by lia;unfold Yj in Keep1,Keep2;rewrite Keep1,Keep2.
exact(conj TabLow TabGap). }
assert(ScanHead:forall area,YhR sys(YcO area) ->YfcQ p head bs pl rows n bo arr tx log buf cell msg fence first area).
{ intros area Seed;subst first.
destruct(YabL start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(YgFk input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(YcO area)Seed
D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor(YcO area tx)Scan)as(packet & stop & PLow & PSpan & Gp & Sp).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab b len ->owns b len)by(intros b len O;now left).
destruct(YkeX input ctxt s0 k out sys p s z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab area owns
D Out To Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts)
(proj2(proj2(proj2(proj2(proj2 Facts)))))Handle(proj1(proj2 Facts)) (conj Lo EndTx)ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gp Sp)as(Gx & Sx & Tx0).
destruct(YljB input ctxt s0 k lower x y head child bs pl rows n bo arr tx log buf cell dir floor msg fence tab(YcO area tx)owns
D U1 P1 Rx ltac:(lia)Active Quiet Run Eq Cover Gx Sx)as(Gy & Sy & _).
exists dir,floor,packet,stop;split;[exact ArrFloor|split;[exact ArrBuf|split;[exact BufFit|split;[exact KeyEarly|split;[exact PLow|split;[exact PSpan|]]]]]].
split;[exact Gy|split;[exact Sy|]].
intros a Ha;rewrite <-(Tx0 a Ha);apply HeadLow.
destruct Ha as[In|Hd].
- destruct In as(_ & In);lia.
- exact(proj1(YaHF p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab owns a Cover Gp Hd)). }
assert(SeedHead:exists address,YFl head tx log address).
{ destruct(YabL start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
destruct(YkdY input ctxt s0 k out sys sc lower bs pl rows n bo arr cell D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1 & log1 & address & J1 & Ts1 & Old).
rewrite J in J1;injection J1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
pose proof(Rollback address Old)as Fields0;pose proof Fields0 as(_ & _ & Z0 & J0 & C0 & _).
destruct(ScanHead _(Yhln sys bo arr pl rows n bs cell Cat))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TxKeep).
exists address.
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
refine(YdVP p p head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ address(fun _ _ O=>O)Group
(YnF p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _(fun _ _ O=>O)Group)
Fields0(fun _ _=>eq_refl)TxKeep _ _).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 Mp);reflexivity.
- pose proof(path_mapped _ _ _ _ M Rx)as Mx.
destruct(YUF input ctxt s0 k lower x child D U1 P1 Rx ltac:(lia)Active)as(rec & Fr1 & Cur & Floor & Bound).
assert(Empty:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Mx);apply(Yca x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
assert(GlX:globals x=globals s)by(destruct(Ybi _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(Key:forall key,YaRX key=true ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key Ok;change(FLOOKUP(globals(Yl head))key=FLOOKUP(globals s)key);rewrite Eq,<-GlX.
exact(YaWD x y child rec key Mx Active Cur Floor Bound Cells Empty Quiet Ok Run). }
destruct journal_globals_fixed as((_ & Fj) & (_ & Fc)).
split;[|split].
+ rewrite Key by(vm_compute;reflexivity);rewrite(Ykey p s child msg te Mp Layout Link(proj1 Facts)Prep);exact Z0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(Yao _ _ Fj(_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal")Ydm preparation=true)_ _ Prep);exact J0.
+ rewrite Key by(vm_compute;reflexivity).
rewrite(Yao _ _ Fc(_,p)(proj1 Mp)(eq_refl:keeps_key(strlit "journal_cap")Ydm preparation=true)_ _ Prep);exact C0. }
assert(Fields:Yhfz start sys head child msg bs).
{ pose proof Facts as(Env & (_ & S152) & (_ & S160) & E1 & E2 & Inputs).
pose proof Layout as(Fr1 & _ & rec & Cur & Top).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Rx)as Mx;pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yaxq input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1 & Cur1 & Bottom & RecFit).
rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(YOm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
assert(GlX:globals x=globals s)by(destruct(Ybi _ _ _ _ Store)as(_ & Gs);rewrite Gs;exact(f_equal snd Same)).
assert(KeepX:forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr).
{ pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(Yfl(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply Ydy;rewrite Gz;exact Key).
destruct(YbE _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_ & _ & Keep).
intros a L;rewrite Keep,Mz;[reflexivity|exact L]. }
subst first.
destruct(Ygub p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab ak child Group Fr1 Links
S152 S160 E1 E2 TabGap)as(hopen & a & storage & RowsP & La & Lb).
destruct(YgFd input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab hopen a storage
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle RowsP Links La Lb Prep)as(PStack & _).
destruct(YbsX input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))
as(ev0 & rec0 & _ & _ & _ & E0p & _ & _ & PlacedP).
unfold YD in E0p;rewrite(proj1(proj2 Layout))in E0p;injection E0p as <-.
pose proof(Yg8N s x child rec(PStack PlacedP)Fr1 Top GlX KeepX)as PlacedX.
assert(EmptyX:Ybd x)by exact(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Rx ltac:(cbn;auto)).
assert(CurX:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by(rewrite GlX;exact Key).
assert(StackX:Ya0 x child rec)by exact(conj Active(conj CurX(conj EmptyX PlacedX))).
destruct(Yljz x y head child rec Mx Fr1 Bottom Top StackX Quiet Run Eq)as(PlacedH & ActiveH & ChildKeep).
destruct(Ykeb input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Prep Links)as(HeightS & To32 & LinksS).
destruct(YdMX input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(MsgS & _).
pose proof(proj1(proj2 Fr1))as RTop;change scratchEnd with 2965299200 in RTop.
change scratchStart with 2952790016 in *.
assert(ChildCell:forall i,i=16 \/i=112 \/i=168 \/i=176 ->Yj head child i=Yj s child i).
{ intros i Slot;rewrite(ChildKeep i Slot);unfold Yj;apply KeepX;intro Bad;apply(f_equal w2n)in Bad.
rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(MsgCell:forall i,i<=168 ->Yj head msg i=Yj s msg i).
{ intros i Fit;assert(B:w2n(msg+n2w i)%w+8<=2952790016)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj;rewrite HeadLow,StoreLow by exact B;reflexivity. }
split;[exact PlacedH|split;[exact ActiveH|split;[rewrite ChildCell by lia;exact MsgS|split;[rewrite ChildCell by lia;exact HeightS|split]]]].
{ destruct Inputs as(ptr & Low32 & High32 & _ & Field & _);exists ptr;split;[exact Low32|split;[exact High32|]].
rewrite MsgCell,To32 by lia;exact Field. }
split.
{ unfold Yj in ChildCell,MsgCell;unfold Ybf,Y8 in LinksS|-*.
rewrite !ChildCell by lia;rewrite !MsgCell by lia;exact LinksS. }
intros Index(b & pl0 & Beacon & Pl0).
destruct(YabL start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out & Out & To).
pose proof(LinksOpen(YkdM input ctxt s0 k out sys sc lower bs pl rows n bo arr cell
D Out To U P Rsc ltac:(lia)Cat CellFit Index(ex_intro _ b(ex_intro _ pl0(conj Beacon Pl0)))))as LinksP.
destruct(YeSB input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg
D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target & Name & _ & _ & Field & _).
destruct(YgFk input ctxt s0 k out sys sc lower bs pl rows n bo arr cell(YcO(fun _ _=>True))(Yhln sys bo arr pl rows n bs cell Cat)
D Out To U P Rsc ltac:(lia)Cat CellFit)
as(tx1 & log1 & buf1 & dir & floor & J1 & KB1 & Front & _ & ArrFloor & ArrBuf & _ & BufFit & KeyEarly & (? & ? & ? & _ & _ & _ & _ & _ & _ & Ts1 & _) & Scan).
rewrite J in J1;injection J1 as <-;rewrite KB in KB1;injection KB1 as <-;rewrite TsSc in Ts1;injection Ts1 as <-.
destruct(Packet dir floor _ Scan)as(packet & stop & _ & _ & Gp & Sp).
assert(LinksPost:Yau s).
{ refine(Yke0 input ctxt s0 k out sys p s lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence tab(fun _ _=>True)_
D Out To Child U P Prep ltac:(lia)Layout Link Env Inputs Handle(proj1(proj2 Facts)) (conj Lo EndTx)ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
(fun b0 len O=>or_introl O)Gp Sp _ LinksP).
intros ptr Rd;rewrite To24,Field in Rd;injection Rd as <-.
split;[exact(YbRq start sys target M(Yad _ _ _ D)Rs Name)|].
destruct(YaEF input ctxt s0 k b sys Yax p pl0 target lower D Beacon Pl0 Rs Name ltac:(lia)U P Child)
as(nib & Nib & Below & Above & _).
split;[exact Above|intros other Other;rewrite Nib in Other;injection Other as <-;exact Below]. }
destruct(YcGf p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab tab Group S152 E1)as(h1 & a1 & H1 & Ta & A1 & Small).
destruct(YdM1 152(or_introl eq_refl)input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab h1 a1
D Rs Child U P ltac:(lia)Layout Link Env Inputs Group(conj Lo EndTx)ltac:(lia)Handle Ta ltac:(rewrite A1;exact S152)H1(fun _=>Small)Prep)as(Gs & _).
pose proof Gs as(hs & ? & ? & ? & Hs & _ & Limit & _);change(w2n hs<=2952790016)in Limit.
assert(CellsF:YdJ child)by(apply YkS;rewrite<-(proj2 Mx);apply(Yca x child _ Mx Fr1);[lia|reflexivity|lia|reflexivity]).
destruct(Yb2l x y child rec Mx Active CurX Bottom Top CellsF EmptyX(or_introl Quiet)Run)as(_ & HeapY & _).
assert(Hh:Yo head hs).
{ change(FLOOKUP(globals(Yl head))(strlit "heap_ptr")=Some(ValWord hs));rewrite Eq.
change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord hs));rewrite HeapY,GlX;exact Hs. }
assert(ByteH:be head=be s).
{ destruct(evaluate_invariants _ _ _ _ Prep)as(_ & _ & Byte & _).
rewrite Byte,(YFv _ _ _ _ At),(YFv _ _ _ _ Rp);reflexivity. }
assert(DomH:memaddrs head=memaddrs s)by(rewrite(proj2 Mh),(proj2(YP _ _ _ _ Prep Mp));reflexivity).
refine(Y3V s head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _(fun _ _ O=>O)Gs)
(YnF head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence tab _(fun _ _ O=>or_introl O)Gh)
hs hs Hs Hh(N.le_refl _)DomH ByteH _ LinksPost).
intros h a0 H0 _ Fit;unfold Yo in H0,Hs;rewrite Hs in H0;injection H0 as <-.
rewrite HeadLow,StoreLow by lia;reflexivity. }
destruct SeedHead as(address & SeedHead).
exists bo,arr,pl,rows,n,bs,cell,tx,log,buf,fence,first,world,item,te,tab,ak.
split;[exact Cat|split;[exact Paid|split;[exact(conj Lo EndTx)|split;[exact J|split;[exact KB|split;[exact Facts|split;[exact Layout|split;[exact Link|split;[exact Links|]]]]]]]]].
split;[exact Work|split;[exact Origin|split;[exact Gap|split;[exact Gaps|split;[exact Gh|split;[exact Ch|split;[exact Ph|split;[exact WarmHead|split;[exact ScanHead|split;[exact Fields|exists address;exact(conj SeedHead(Storage address SeedHead))]]]]]]]]]].
Qed.
End QXr.

Module Qc7l.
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
Import alignment.
Import Qc4 QcH QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.

Import Qnw QHk QNX Qrh QiI QQ Qf3.

Import QLR Qo7 Qxe QmA QfB.

 
Definition YeGe(zs:YzA):YzA:=
fun ad j b n=>zs ad j b n /\16<=n.

Lemma YgVe(s:S)hp dir ps rs zs:
YcF s hp dir ps rs zs ->
YcF s hp dir ps rs(YeGe zs).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]).
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span &
(p & m & Hd & L & U) & (q & r & Buf & B & E)).
exists l,data,n,cap;do 8(split;[assumption|]);split.
+ exists p,m;split;[split;[exact Hd|lia]|lia].
+ assert(Min:16<=Ywv k)by(destruct k;cbn;lia).
exists q,r;split;[split;[exact Buf|nia]|lia].
- exact Rc.
- intros ad j b n A[Z _];exact(Cov ad j b n A Z).
- intros ad peer j b n A B[Z _];exact(Sep ad peer j b n A B Z).
- intros ad peer i j A B Diff b n p k[Z _] [W _];exact(Pair ad peer i j A B Diff b n p k Z W).
- intros ad j b n A[Z _];exact(Fit ad j b n A Z).
Qed.

Lemma YlUF(s t:S)dir hp top parts records zones ws item next:
Yaz5 s dir ->YaA s ws item ->YaA t ws next ->Yo6 hp item next ->
YcF s hp dir parts records zones ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n,Yea s hp dir parts records zones b n ->
forall a,YA b n a ->memory t a=memory s a) ->
Yaz5 t dir.
Proof.
intros(h & ps & rs & zs & D & Gap)Before After Step Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yo in P,Q;rewrite Q in P;injection P as <-.
exists top,ps,(Ysr s hp dir),(YeGe zs);split.
- apply YgVe.
refine(YoN s t hp top dir ps ps _ zs
(YJX s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YFP s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A(Z & Size).
destruct(live_cache_unique t ws next w q After Live)as(-> & ->).
pose proof(A _ _ _ D)as RecordAt.
destruct D as(_ & _ & _ & Bounds & _ & [_ _ Cov _ _ Fit]).
destruct(Cov ad j b n RecordAt Z)as(x & m & R & L & U).
destruct(Bounds x m R)as(Low & _).
refine(Step b n ltac:(lia)Size(Fit ad j b n RecordAt Z)_ c k Seg).
intros u l I;exact(Gap ws item Before u l I ad j b n RecordAt Z).
Qed.
End Qc7l.

Module Qum.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN.
Import Qab Qew Qah QbM Qcy Qgp QiS QdJ Qad Qaq QQ Qac Qae Qul Qaf QjG QlH Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qus QmO Qc7l QLR Qig QbwY.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YRY(Live:S->Prop) (s x:S):live_history Live s x ->QbE.driver_prefix s x.
Proof. intros H;destruct H;[constructor|econstructor 2;eassumption]. Qed.

 
Theorem YbH4(Live:S->Prop)head dir ceiling high lo owns:
mapped head ->YeO dir lo ceiling owns head ->Yaz5 head dir ->
YaBC Live head dir ceiling high lo owns ->
(forall x,live_history Live head x ->Yal Yap x=true ->high+1<clock x ->
exists w item,YaA x w item) ->
(forall last,live_history Live head last ->high+1<clock last ->Y3w head(clock last-1)) ->
forall x,live_history Live head x ->Yal Yap x=true ->high+1<clock x ->
Yaz5 x dir.
Proof.
intros M Cover Seed Writes LiveAt Moves x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Ycep head(YcY head)dir eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Prefix On Run La Lb).
destruct(LiveAt a P On ltac:(lia))as(ws & item & Cache).
destruct(LiveAt b Hb Again Time)as(w & next & New).
pose proof(YAe Live head dir ceiling high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M(Ycf head a Prefix))as Ma.
destruct(Ydzs a b hp(proj1 Ma)H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Cache as(_ & _ & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
refine(YlUF a b dir hp top parts records zones ws item next(IH On ltac:(lia))Cache New _
Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
+ destruct(classic(Y5l a b ws(Yv item)))as[Change|Same].
* exact(Moves b Hb Time a b Prefix On Run Again ltac:(lia)hp ws item next H Cache New Change).
* pose proof(YaGD a b ws item next Cache New Same)as E;subst next.
intros p len _ _ _ Gap;exact Gap.
+ refine(Yao(strlit "bal_accounts")YgW _(YU,dec_clock a)(proj1 Ma)_ _ _ Run);
vm_compute;reflexivity.
Qed.
End Qum.

Module QbZj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA QlV QcH Qos QalQ Qb9 Qpa Qbdt Qas QY Qep Qah QQ QgK Qo7 Qi0 QN Qaq Qar Qmd Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YllX {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->
evaluate(epilogue_call,x)=(None,y) ->YjD x y ->YHF x y log ->
Yb1 x y bs tx msg fence first ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
Ykh y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
exists ws item,YaA x ws item /\YaA y ws item.
Proof.
intros M Before Low Run(_ & _ & Dom & Mono)Pass Preserve
((ws & item & Gaps & Placed & Live & Rt) & _ & _ & address & lo & prior & Lower & Rx & Floor & Gap).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BT & _).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Id & End & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YR bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early /\len=span) \/YnD ws item b len ->
forall a,YA b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(YHH x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
+ destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:YaA y ws item).
{ pose proof Next as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(Yh4 x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(Yao _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(Yrp x y ws bs l u(Yv item)Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbZj.

Module QbUb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import QcH Qos Qah Qoc QN9 QQ QsS Qac QgK QqQ QN QdO Qad.
Import Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YeXH {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->evaluate(YoH,s)=(None,t) ->Yl last=Yl t ->
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
Ykh last bs pl rows n bo arr tx log builder msg fence first /\
Yb1 s last bs tx msg fence first /\
exists ws item,YaA s ws item /\YaA last ws item.
Proof.
intros M Run E(ws & item & Gap & Placed & Live & Tables).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YMG s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Ylu \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yao k(fun _=>false)_(YoH,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoH=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal(@be 64 F)E)B).
pose proof Live as(h & H & A & Cap & Low & Cache).
assert(Ptr:Yo last h)by(unfold Yo;rewrite Key by(cbn;tauto);exact H).
assert(New:YaA last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(YDK s last h h ws item Cache(N.le_refl _)Dom Byte(Key _(or_intror eq_refl))_).
intros;now rewrite Mem. }
assert(Pass:Yb1 s last bs tx msg fence first).
{ intros owns RT.
refine(YEO s last bs tx msg fence first h h _ RT H Ptr A
(conj(N.le_refl _)Cap) (Key(strlit "bs")ltac:(cbn;tauto)) (Key(strlit "ts")ltac:(cbn;tauto))Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo & hi & L & Forest).
destruct Cache as(_ & (_ & Slot) & _ & Older & _).
exists lo,hi;split;[exact L|].
refine(Yrp s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End QbUb.

Module QaGD.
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
Import QaA QgD QcH QalQ Qf3 Qb9 Qpa QaRe Qas QdI QQO Qv2 Qbj Qaj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab QJ Qac QgK Qabi QiS Qje QbZj Qi0 QbUb QqQ QN QG Qad QcC.
Import Qep QaPc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Y7T {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbH bs tx log bo arr floor ->Yau x ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qep.epilogue_call,x)=(None,ep) ->
Yau ep /\YjD x ep /\Yb1 x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(Y7I x ep(proj1 M)Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(conj(Yb8 x ep Eq Links)(conj(Ymc x ep Eq) (Ya1 x ep _ _ _ _ _ Eq))). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Fe Links)Bounds
(Y6v x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_ & End & High & Move & _).
split;[exact(Yb8 last ep Fl End)|].
split.
- exact(Yn3 x e ep(Ymc x e Fe)(Yn3 e last ep High(Ymc last ep Fl))).
- exact(YeA x e ep _ _ _ _ _(Ya1 x e _ _ _ _ _ Fe)
(YeA e last ep _ _ _ _ _ Move(Ya1 last ep _ _ _ _ _ Fl))).
Qed.
End QaGD.

Module Qb4W.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QgD Qh8 QT QlI QeO QzF Qcz QaV QQ Qab QaC QcO QJ Qac QnF QblX Qni QcU Qic QN QBO Qav QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yi4B {F}(s t:state 64 F)p:
mapped s ->w2n p<scratchStart ->evaluate(Ywz,s)=(None,t) ->
Yce s ->memory t p=memory s p.
Proof.
intros Ms Below Run(ev & rec & Fr & Low & Gap & Ez & Cz & Bz & Sz).
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
exact(proj2(YsT en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.

Theorem YcTc {F}(ep t:state 64 F)p lower:
mapped ep ->w2n p<scratchStart ->evaluate(YfB,ep)=(None,t) ->lower<=clock t ->
(forall en r z,reached YfB ep finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
memory z p=memory en p /\Yce z) ->
memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(YaR0 _ _ _ _ _ _ _ _(reached_root YfB ep)Arm)as(v & u & [= <-] & Invoke & Run & ->).
destruct(YcZb _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en & Here & Edge & Entry & Out).
change(Yl en=Yl ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv & z & Ret & Exit & Time)|(exn & z & Throw & (h & last & Caught & H & Err & Hand & End) & Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit)
(eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep & Stack).
assert(Sh:Yce h)by(change(Yce(Yl h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End)
(eq_trans(Yi4B h last p(path_mapped _ _ _ _ M Caught)Below Hand Sh)
(eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End Qb4W.

Module QaOM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QalQ QasL QaNl QY QT QuV QrK Qaoq QF9 QcC.
Open Scope N_scope.
Import alignment.

Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YPF(w2n tx)prior ->Yau x ->w2n b+len<=w2n tx ->
Ybtq x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & Rt & _).
pose proof Rt as(top & os & fs & ws & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
assert(Above:forall i tab,w2n i<w2n count ->Yj x(YgA log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
assert(Field:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(YUJ off I)as(spec & Tin & _ & Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:Ybtq x log bs 80).
{ refine(YbHx x bs pl rows n bo arr tx log address builder msg fence first(w2n tx)
(YR bs pl rows n bo arr tx log builder fence first)bs 80
(ex_intro _ prior(conj Live Floor))Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as <-;left.
pose proof(Above i _ Lt T);pose proof(YqX x h r c k Ready Seg);lia. }
destruct Base as(hp & allrows & rn & H & Al & Lim & N & Gr & _ & Targets & _).
rewrite Name in N;injection N as <-.
set(P:=fun tab=>exists i,w2n i<w2n count /\Yj x(YgA log i)0=Word tab).
destruct(Yc8y P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _(conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & i & Lt & T).
destruct(proj1 Gr r J)as(R & Apart);split;[exact R|].
intros d l c k[[-> ->]|Log]Seg.
* left;pose proof(Above i _ Lt T);pose proof(YqX x hp r c k R Seg);lia.
* exact(Apart d l c k(or_intror Log)Seg).
+ intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End QaOM.

Module QaIY.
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
Import alignment.
Import QgD QbM Qas Qa2 QdI QdJ QuV QhX Qj8 QQ Qaoq Qac Qgp Qa0q QaOM Qabi Qi8 QN Qad Qa4 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,YpX s dir(w2n tx)parts records zones index.

Lemma Yevy e w address prior:
mapped e ->Yau e ->YbH bs tx log bo arr floor ->
YqY e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF(w2n tx)prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor(parts & records & zones & index & Seed)W.
destruct(YJ2 e w bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YU7 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & (_ & _ & Dom & Mono) & _ & Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=Yae false ->
FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(YJ2 e x bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YU7 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path)as(Mx & _).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(YbD k _(Ybw k 10)journal_body
ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x)u _(proj1 Mx)B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))IH). }
pose proof Seed as(hp & Dir & (Pieces & Idx) & Name & Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_ & _ & _ & _ & _ & _ & (p & _ & _ & _ & Ptr & _ & Limit & _) & _).
assert(E:p=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top & Pt & Grow & _).
exists parts,records,zones,index.
refine(YM6 e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte
(Keys _(or_introl eq_refl))(Keys _(or_intror eq_refl))_).
intros b len Part.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(YmL _ _ _ _ _ _ Dir b len P)as(L & Size & End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L & Width & Wide & Content).
destruct(YgU _ _ _ _ _ _ Content L Wide b len S)as(U & Size & End).
exact(conj U(conj Size(conj End(Idx index Name(conj L(conj Width(conj Wide Content)))b len S)))). }
destruct Fit as(L & Size & End & Before).
refine(proj2(Pass b len(fun _=>False)L Size _
(journal_before_transaction e bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;exact End.
Qed.

Lemma frozen_same(a e:state 64 F):
mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->
FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->
FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->
FLOOKUP(globals e)(Yae false)=FLOOKUP(globals a)(Yae false) ->
Frozen e.
Proof.
intros M(parts & records & zones & index & Seed)Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp & (H & _) & _).
assert(He:Yo e hp)by(unfold Yo;now rewrite Ptr).
exists parts,records,zones,index.
refine(YM6 a e dir _ _ _ _ _ hp hp Seed M H He(N.le_refl _)Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.

Theorem Ya4A(a ep:state 64 F)address:
mapped a ->Yau a ->YbH bs tx log bo arr floor ->
YjE a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
YlH a bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
Yx0 a dir(w2n tx) ->
Yf78 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds(prior & State & TxFloor)Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(YHZ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)_ _ _);
rewrite(f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(Yb8 a e Fe Links)as L.
pose proof(Yevy e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(YJ2 e w bs pl rows n bo arr tx log buf address msg fence first floor
M L Bounds(YU7 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path))as Mw.
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _ _);
rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts & records & zones & index & Found).
exact(YbH0 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tx) (w2n tab)
(proj2 Init) (Yarv en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End QaIY.

Module QbPN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc5 QZe QMn Qcz QbF Qba5 QbK QaV Q8J QBT QQv QQ Ql5 QgR Qab Qao QJ QaW Qag QnF QsC QauK Qis QcU QN QOC Qln Qa3 QbU QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Definition Yey8(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Yy4 f=finish_other ->
(f<>strlit "state_restore" ->f<>strlit "create_finish" ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args) ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem YcTm(en z:state 64 F)r lower watch:
mapped en ->Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->Yag2 en bs tx msg fence first ->
YdLG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower ->
Yey8 en lower watch ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->memory z watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)Calls Other Run Flow Cut Init.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->YatE x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx & Same).
split;[exact(Yb6i bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcz.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qis.YvX Qcz.finish_body en P Qcz.finish_body).
{ refine(YcV6 Qcz.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YamQ en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(Yqg _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[YaoS]in H;destruct(Yi5 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YT4 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YalI _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR x de k ev dst Off Ev Dst);cbn;split;[apply(Ypy ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YP _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YM2 x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yy4 f)eqn:Kind.
- left;unfold YM2;rewrite Kind;exact Logic.I.
- left;unfold YM2;rewrite Kind;exact(YamQ en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site(proj1 R)).
- left;exact(Site(proj1 R)).
- exfalso;rewrite(Ydne f Kind)in Here;exact(YbGO en x site args Lex Here).
- right;intros(Rg & Same).
destruct(Other site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body)Kind Site Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx
(Yb2g x y f args body ls rt o Mx(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Pz:P z).
{ refine(Plan _ _ _(lr0 _ _)(Intro en M(conj Init eq_refl))Run _).
destruct r as[[]|];cbn in Flow|-*;auto. }
exact(proj2(Get z Pz)).
Qed.
End Body.
End QbPN.

Module QaFq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QdI QbC QQO QG7 QuV QQ Qab Qd7 Qao QJ Qgp QaIY QaXc Qa0q QsC Qabi QcU Qic QN Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition YaOv(root:prog 64):=forall q args s ls rt rv z,
reached root entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->Yau call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
Yx0 call dir(w2n tx) /\
exists address,YjE call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem Ydzk root:mapped entry ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->YbH bs tx log bo arr floor ->
YaOv root ->
YdLS bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns root entry lower.
Proof.
intros M Base Room Bounds Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time(R & Links).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcG s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z rv Eq Ev)as ->.
exact(conj(YfV call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(Yb8 call(empty_locals call)eq_refl Links)).
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(Limit & address & Live).
pose proof(Ya4A bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
split.
+ destruct(Y0i call z _ Ev)as(last & W & _ & ->).
destruct(Ya40 bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(YfV last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YcTr bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ exact(proj1(Yc1y call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds
(YdvT call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)Live)Ev)).
Qed.
End Writers.
End QaFq.

Module QbuP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QdI QQO QG7 QuV QaV QQ Qab Qd7 Qao QJ QaFq QaOM Qabi QcU QN Qaq Qad Qam Qak6 QcC.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(Yh guestFn_state_restore).

Theorem Yf7o root:mapped entry ->
YbH bs tx log bo arr floor ->
YaOv entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->YJ q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reg call owns /\Yau call ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,YA b len p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R & Links)b len L Size End p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcG s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YaSp call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(Y0i call z _ Ev)as(last & W & _ & ->).
destruct(YJ2 call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds(YU7 call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
assert(Below:forall top,Yo call top ->w2n b+len<=w2n top).
{ intros top Q;change(Yo call hp)in H;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Links End)as Group.
exact(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell).
Qed.
End Writers.
End QbuP.

Module QbZk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qas Qh8 QdI Qc5 QbC QZe QMn Qcz QbF QbK QaV QQ Qab Qao QJ QaFq QbuP QbPN QMf QblT QsC QauK QcU Qaa QN Qaq Qa3 QG QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Definition Yf7H(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,
(f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->
lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
End Body.

Lemma YfYp f:
finish_allow f=true ->Yy4 f=finish_other ->f<>strlit "state_restore" ->
f=strlit "create_finish" \/f=strlit "rollback_child_access" \/
f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata".
Proof.
unfold finish_allow;rewrite existsb_exists.
intros(g & In & Same);apply bool_decide_spec in Same;subst f.
cbn[finish_names List.map List.In]in In.
repeat destruct In as[<-|In];try contradiction;try discriminate 1;intuition.
Qed.

Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem Ydzt initial(ep en:state 64 F)lower base len watch:
mapped initial ->reached QG.entry_call initial YfB ep ->mapped ep ->
reached YfB ep Qcz.finish_body en ->
Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB ->
YD4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ->
Yag2 en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YA base len watch ->
Yf7H bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
Yey8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(Ydzk ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(Yf7o ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Ycvr en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YdLN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room
(Yqg _ _ _ _ _ At Empty)Enter Body End
(YaQc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB body _ Inside All)Other R).
+ exact(Four site f args x body ls rt o y(YfYp f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QbZk.

Module Qbl8.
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
Import QaA QgD QPb Qas Qep QdI QdJ QQO QuV QaKA QhX QaD Qj8 QQ Qac Qgp QaIY Qabi Qi0 Qi8 QN Qaq QaO Qad Qa4 QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YkHM {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor prior:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
YqY en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
witer journal_guard journal_body en last ->
YqY last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior.
Proof.
intros builder M Links(Before & After & Bo & Arr & _) (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv)W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(Yak2 en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,items;exact Next.
Qed.

Section RestoreStart.
Context {F:Type}(bs pl rows n bo arr tx log buf dir msg fence first:word 64).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,YpX s dir(w2n tx)parts records zones index.
Definition YaV3(s:state 64 F):=
Frozen s /\exists address,YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Lemma YcTA(x y:state 64 F):
mapped x ->Yl y=Yl x ->YaV3 x ->YaV3 y.
Proof.
intros M E(Hold & address & Live);split.
- refine(frozen_same tx dir x y M Hold(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_ _ _);
rewrite(f_equal(@globals _ _)E:globals y=globals x);reflexivity.
- exists address;exact(YXC x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live).
Qed.

Theorem Ybsw(a ep:state 64 F)frames floor cell packet bytes:
mapped a ->Yau a ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
YlH a bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yx0 a dir(w2n tx) ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
YaV3 ep.
Proof.
intros Ma Links Bounds(_ & _ & _ & address & lo & prior & Low & State & Floor & _)Packet Limit Epi.
assert(Start:Frozen a).
{ destruct Packet as(hp & p & r & z & old & fresh & index & H & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
destruct Limit as(top & parts & records & zones & Dir & Reads).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as <-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }

assert(Seed:YaV3 a).
{ split;[exact Start|exists address,prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]]. }
destruct(Y7I a ep(proj1 Ma)Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(YcTA a ep Ma Eq Seed).
- assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YcTA a e Ma Fe Seed)as(Hold & addr & items & Live & Fit).
pose proof(Yb8 a e Fe Links)as L.
pose proof(proj1(YJ2 e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me L Bounds(YU7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first items Live)W))as Ml.
apply(YcTA last ep Ml Fl).
split.
+ exact(Yevy bs pl rows n bo arr tx log buf dir floor msg fence first e last addr items Me L Bounds Live Fit Hold W).
+ exists addr,items;split;[|exact Fit].
exact(YkHM e last bs pl rows n bo arr tx log buf addr msg fence first floor items Me L Bounds Live W).
Qed.

Theorem Ybsy(x y:state 64 F)floor:
mapped x ->YbH bs tx log bo arr floor ->
YaV3 x ->Yk5 x y ->
Yx0 y dir(w2n tx) /\
exists address,YjE y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros M(BL & LB & BA & AT & _) ((parts & records & zones & index & Seed) & address & prior & Live & Fit) (G & D & B & W).
pose proof Live as(rn & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _).
assert(Ptr:Yo y hp)by(unfold Yo;now rewrite G).
split.
- apply(Yarv y dir _ parts records zones index).
refine(YM6 x y dir _ _ _ _ _ hp hp Seed M H Ptr(N.le_refl _)D B _ _ _);[now rewrite G|now rewrite G|].
intros b len P a C;apply W.
destruct Seed as(h & Dir & _ & _ & Ready).
pose proof(proj1 Dir)as A;unfold Yo in A,H;rewrite H in A;injection A as <-.
change(w2n hp<=scratchStart)in Max;unfold YA in C.
destruct P as[J|I].
+ pose proof(YmL _ _ _ _ _ _ Dir b len J)as(_ & _ & End);lia.
+ destruct Ready as(L & Width & Wide & Content).
pose proof(YgU _ _ _ _ _ _ Content L Wide b len I)as(_ & _ & End);lia.
- exists address,prior;split;[|exact Fit].
refine(Yb9z x y hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior
Live _ _ _ _ BL ltac:(lia));try now rewrite G.
constructor;[exact H|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End RestoreStart.
End Qbl8.

Module Qano.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam Qaf Qax Qao QJ Qbi QQ QPb QCJ QaFi Qap QaE Qcz Qh8 Q7q QOw QAU Qjq QN QT Qac.
Open Scope N_scope.

Definition Yc56(p:prog 64):=match p with
|panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore")
|_=>false end.
Definition YcH7(f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Local Example no_nested_restore:
forallb(YaE Yc56 YcH7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Lemma restore_free {F} p(s:state 64 F)q u args:
code s=Yi ->excludes_site Yc56 YcH7 p=true ->
reached p s q u ->YJ q(strlit "state_restore")args ->False.
Proof.
intros C Check Path Here.
pose proof(YaT Yc56 YcH7 no_nested_restore p s q u C Check Path)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
Qed.

Definition YaRd(p:prog 64):=forall {F}(s:state 64 F)child q u args,
mapped s ->YD s child ->YG child ->
reached p s q u ->YJ q(strlit "state_restore")args ->Yk5 s u.

Lemma YkLu p:excludes_site Yc56 YcH7 p=true ->YaRd p.
Proof.
intros E F s child q u args M A R Path Call.
exfalso;exact(restore_free p s q u args(proj1 M)E Path Call).
Qed.

Lemma YdSr k sh e p:YaRd p ->YaRd(Dec k sh e p).
Proof.
intros P F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;exact(P _(set_var k val s)child _ _ _ M A R Rest Call).
Qed.

Lemma YkLC p t:YaRd p ->excludes_site Yc56 YcH7 t=true ->YaRd(Seq p t).
Proof.
intros P Free F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst.
- exact(P _ _ child _ _ _ M A R Rest Call).
- exfalso;eapply restore_free;[|exact Free|exact Rest|exact Call].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.

Lemma YgUD g p t:YaRd p ->YaRd t ->YaRd(If g p t).
Proof.
intros P Q F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[contradiction|].
inversion Step;subst;destruct(negb _)in Rest;[exact(P _ _ child _ _ _ M A R Rest Call)|exact(Q _ _ child _ _ _ M A R Rest Call)].
Qed.

Lemma YfP2:YaRd YXw.
Proof.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(_ & <-)|(a & x & Step & Rest)].
- repeat split;intros;reflexivity.
- inversion Step;subst;exfalso.
refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply Yeh;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
Qed.

Lemma YhXL:YaRd YcjW.
Proof.
rewrite create_handler_shape;apply YdSr.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)].
{ destruct Call as[Bad _];discriminate Bad. }
inversion Step;subst.
- exfalso;refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply Yeh;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
- assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as Eq;subst body.
match goal with E:evaluate(_,?en)=(Some(Exception _ ?err),?z) |- _=>
destruct(Ybcp en child z err M A E)as(G & D & B & W)end.
assert(Fee:YLC s u0 child).
{ refine(conj G(conj D(conj B _)));intros a H;apply W;intros i I;apply H;cbn in I|-*;tauto. }
rewrite deposit_exception_shape in Rest.
destruct(Ya5 _ _ _ _ Rest)as[(<- & _)|(p & y & Next & Hit)];[contradiction|].
inversion Next;subst.
+ pose proof(@YfP2 F(set_var(strlit "err")exn(set_locals(locals s)u0))child q u args)as Here.
assert(Mu:mapped u0)by(eapply YP;[eassumption|exact M]).
assert(Au:YD u0 child)by(unfold YD;change(globals u0=globals s)in G;now rewrite G).
destruct(Here Mu Au R Hit Call)as(G1 & D1 & B1 & W1).
refine(conj(eq_trans G1 G)(conj(eq_trans D1 D)(conj(eq_trans B1 B)_))).
intros a Low;exact(eq_trans(W1 a Low)(Y6p s u0 child R Fee a Low)).
+ exfalso;refine(restore_free _ _ q u args _ _ Hit Call);[|reflexivity].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)Next)).
Qed.

Lemma YiLx:YaRd Qcz.finish_body.
Proof.
do 11 apply YdSr.
apply YkLC;[change(YaRd Yco)|vm_compute;reflexivity].
destruct failed_prefix_shape as(First & Snap & Cond).
rewrite First;apply YgUD;[|apply YkLu;reflexivity].
rewrite Snap;apply YdSr;rewrite Cond;apply YgUD;[exact YhXL|exact YfP2].
Qed.

Lemma Ybo7:YaRd YfB.
Proof.
apply YdSr.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(a & x & Step & Rest)];[destruct Call as[Bad _];discriminate Bad|].
unfold YGZ in Step;inversion Step;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)finish_decl L)as -> end.
exact(@YiLx F(set_locals ls(dec_clock s))child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.
End Qano.

Module Qb4X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qc5 QbF QaV QQ Q6E Qbf9 QaH Qd7 QJ QsC Q6u QcU QbSl QN Qaq Qay QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Lemma YdzE(x z:state 64 F)args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->Ybd x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold Yabb in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(YdQ2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbSl.Yb9f x _ body ls rt(proj1 Mx)Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(YdQ0 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.

Lemma YcS4(x z:state 64 F)args body ls rt r base len watch:
mapped x ->owns base len ->YA base len watch ->w2n watch+8<=scratchStart ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "rollback_child_access")args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Cell Below Enter call Body End Site R.
unfold Yabb in Site.
assert(Nd:bool_decide(strlit "rollback_child_access"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Rd in Site.
destruct(YcG x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
* destruct Matched as(child & Ch & Ac & St).

exact(proj2(Ycsn call z child rv Mx Ch Ac St Body)watch Below).
* destruct(Site Different R)as(Bs & Tx & Msg & ch & h & ac & sk & Ch & Fr & Access & Links & _).
destruct(YaQ YI(Yh guestFn_rollback_child_access)call)as(k & Work).
destruct(YagV call z bs tx msg fence first owns ch h ac sk rv k Mx Ch Fr Access Links
(proj1(proj1 R))Bs Tx Msg Body Work)as(_ & _ & Keep & _).
exact(Keep base len watch Owned Cell).
Qed.
End Body.
End Qb4X.

Module Qbp7.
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
Import QbL QGm QabO Q9E QT QU QOv Qc5 Qm5 Qap Qf7 QaE Qabj Qm4 QaV QQd QQ QgR QxN Qd7 Q9B Qao QJ QsC QcU QeX QN Qa3 QbaU Q8r QKb QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcf Qbe0 QaRk.
Import extra.
Import SourceSemantics.

Import QaA QgD Qb9 Qas QbF QdX QlB QP7 Qh5 QaG Qaz QaO.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Definition Yb0O(u:state 64 F)parent:=
exists previous rest,
Yge u parent /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
Ycp u parent previous /\Y37 u parent previous rest bs tx msg fence first.

Lemma YdzH(x z:state 64 F)args body ls rt r watch:
mapped x ->w2n watch+8<=w2n tx ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "incorporate_child_on_success")args ->
G call ->
memory z watch=memory call watch.
Proof.
intros Mx Low Enter call Body End Site R.
unfold Yabb in Site.
assert(Nd:bool_decide(strlit "incorporate_child_on_success"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Nr:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "incorporate_child_on_success"=strlit "incorporate_child_on_success")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Nr,Rd in Site.
destruct(Site R)as(parent & Active & Placed & Nonempty).
destruct(YcG x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yajv call parent))as[Zero|Other].

- pose proof(proj1(proj1 R))as(hp & os & fs & ws0 & Ptr & Al & Max & _ & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj1(YbYl call z parent rv Mx Active Placed Zero Body))watch ltac:(lia)).
- exact(proj2(Nonempty Other)watch Low).
Qed.
End Body.
End Qbp7.

Module QaaV.
Import Qa5.
Import QdA QbE Qbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgD Qas Qh8 Qep QU QdI QbC Qcz QiR QuV Qa1 QaV QQ QaQ Qab QcO QJ Qac Qb4W QaGD QaIY QaXc Qa0q QmO QnF QsC Qi0 Qec QcU Qic QN Qaq QcC.
Import QtU QbPN QauK QbK QbF Qaa.
Import QbZk QaFq Qbl8 QMf Qano QPb QaPc QG QaE.
Import Qb4X Qao Qa3.
Import Qaz Qbp7 QOv Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yanm(en:state 64 F)lower:=
forall site args x body ls rt r z,
lreach Qcz.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
G call ->forall parent,YD x parent ->YG parent ->~Yajv call parent ->
Yb0O bs tx msg fence first x parent.

Definition YaOs(en:state 64 F)lower(watch:word 64):=
forall site args x body ls rt r z,
lreach Qcz.finish_body en site x ->YJ site(strlit "create_finish")args ->
QJ.entry_call x(strlit "create_finish")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "create_finish")args ->
G call ->memory call watch=memory en watch ->memory z watch=memory call watch.

Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->Ydx L s a lower ->
L a ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->G ep ->
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
Yag2 en bs tx msg fence first ->Yanm en lower /\
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YA base len p ->
YaOs en lower p.

 
Definition covered_finish_inputs(start s:state 64 F)lower sel :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<clock b ->Ydx L s a lower ->L a ->forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
YeO dir(w2n arr+128) (w2n tx)sel a ->
(exists pre,QbE.driver_prefix s pre /\Yal Yap pre=true /\
lower+1<=clock pre /\Yl a=Yl pre /\YbL start pre /\
YbLS pre bs tx msg fence first) /\
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).

Theorem finish_arm_words start s lower sel:
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YD4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs start s lower sel ->
finish_body_words s lower sel ->
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower<clock b ->Ydx L s a(lower+1) ->
L a ->L b ->YeO dir(w2n arr+128) (w2n tx)sel a ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YA base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin(Ga & Sa)Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:Ydx L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames & Head).
pose proof(Y21 _ _ _ _ _ Read)as Keep.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:YjE a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(Yb0I bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi
(Ya40 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(Ya4A bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold YA in Cell;lia. }
refine(YcTc ep b p lower(YP _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(YfV ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|
exact(Yb8 ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(YaP9 start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybd a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(YcTm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (Yqg _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Ybsw bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:YD ep ev).
{ unfold YD;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Ybsy bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YP _ _ _ _ Epi Ma)Bounds Seed0
(YaaV ep site call eq_refl(@Ybo7 F ep ev q site args(YP _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(YaQc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfB ep Path(Publish a At Names))as All.
refine(Ydzt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YP _ _ _ _ Epi Ma)HereEn(Yqg _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(lia)
(Sizes base len Pick)High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YdzE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YA in Cell;lia) (Yqg _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(YcS4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx(Incl base len Pick)Cell Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* exact(YdzH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold YA in Cell;lia)Enter Eval End Other Reg).
Qed.
End Driver.
End QaaV.

Module QdHo.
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
Import QaTh QU Qjq Qcz Qow Qap Qf7 QaE Qabj QOg Qao QJ Qac QaaV QaTZ QaUK QcLz QaRk QalV QxF QS7 QN Qa3.
Import QY Qc6J QalH QdX QwM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Lemma Yi6D(en s x:S)site args:
code en=Yi ->reached Qcz.finish_body en YdO s ->
lreach Qcz.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args ->
Yl x=Yl s.
Proof.
intros M Visit Lex Call.
pose proof(YfYc en s M Visit)as At.
destruct(YaHe en x site args Lex Call)as[Arm|Arm].
- destruct(YaNT en x site args Lex Call Arm)as(sn & mid & ds & v & _ & _ & _ & _ & D & _ & _ & _ & -> & _).
rewrite(Ybd7 en ds s D At);reflexivity.
- destruct Arm as(ds & D & _ & _ & _ & -> & _).
rewrite(Ybd7 en ds s D At);reflexivity.
Qed.

Theorem Yi6F(en s:S)child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower:
code en=Yi ->reached Qcz.finish_body en YdO s ->
YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
YG child ->w2n child+280<=w2n parent ->
Yc13 en s child rec parent prev kind message ->
Yge en parent ->
Ycp en parent prev ->Y37 en parent prev rest bs tx msg fence first ->
Yaom en bs tx msg fence first ->
(kind=n2w 2 ->forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->
deposit_effect en mid child parent prev rest bs tx msg fence first) ->
Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M Visit Ev Cur Fc Gap Switch Placed Full0 Resources Roots Create
site args x body ls rt r z Lex Here Enter call Eval End Time Reg p Active Fr Nonempty.
pose proof(Yi6D en s x site args M Visit Lex Here)as Eq.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(p=parent)by(unfold YD in Active,Ev;rewrite G,Ev in Active;now injection Active).
subst p.
assert(Mid:exists mid,Yl x=Yl(Ye2 mid parent prev) /\
deposit_effect en mid child parent prev rest bs tx msg fence first).
{ destruct Switch as[(_ & A & _)|(Two & sn & mid & L & Same & K & Ch & Msg & Run & _ & Sw)].
- exists en;split;[exact(eq_trans Eq A)|].
split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- exists mid;exact(conj(eq_trans Eq Sw)(Create Two sn mid L Same K Ch Msg Run)). }
destruct Mid as(mid & Sw & Effect).
destruct Effect as((High & Keys) & Transfer & Back).
destruct(YfOl en mid parent prev rest bs tx msg fence first Transfer Back Resources Roots)as(Rm & _).
destruct(YheY mid x parent prev rest bs tx msg fence first Sw Rm)as(Rx & _).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Sw).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
exists prev,rest;split.
- destruct Placed as(b & sp & cap & fp & top & W).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Sw:globals x=globals(Ye2 mid parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
- split;[now rewrite G|split;[|exact Rx]].
refine(YmX en x parent prev Full(eq_trans(f_equal memaddrs Sw)D)_ _).
+ intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Sw:globals x=globals(Ye2 mid parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
+ intros;rewrite Mem;now apply Cells.
Qed.
End QdHo.

Module QcMt.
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
Import QaTh QU Qjq Qcz Qow Qap Qf7 QaE Qabj QOg Qao QJ Qac QaaV QaTZ QaUK QcLz QaRk QalV QxF QS7 QN Qa3.
Import QdHo QalU QapI QcW QQ QY Qaa QaV Qce QbF Qab.
Import QzZ Qcc QaA Qas QaR.
Import QdX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.


Theorem Yi6E(en z:S)child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower r:
mapped en ->YaK en child rec((parent,prev)::rest) ->Ybd en ->
YG child ->w2n child+280<=w2n parent ->
Yge en parent ->
Ycp en parent prev ->Y37 en parent prev rest bs tx msg fence first ->
YZ en bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->
(forall message,Yiq en rec parent prev(n2w 2)message ->forall sn mid,reached Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->
Yj mid rec 8=panSem.Word prev /\deposit_effect en mid child parent prev rest bs tx msg fence first) ->
Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M(A & R & Sp) (empty & Empty)Fc Gap Out Full Resources Tables Cover Run Flow Create.
assert(Roots:Yaom en bs tx msg fence first).
{ exists owns;split;[exact Tables|split;[apply Cover;left;left;left;auto|split;apply Cover;[left;right;auto|right;auto]]]. }
assert(Link:exists kind message,Yiq en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail & Eq);injection Eq as <- <- <-;exists k,m;exact Saved. }
destruct Link as(kind & message & Link).
destruct r as[result|];[|contradiction].
assert(Returned:((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct result as[| | | |rv|tag ex|evt];try contradiction.
- left;exists rv;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
assert(Keep:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ enough(Dispatch:exists s last,reached Qcz.finish_body en YdO s /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
evaluate(YdO,s)=(Some result,last) /\Yl last=Yl z).
{ destruct Dispatch as(s & last & Visit & Cur & Exec & Same).
pose proof(proj2(YaNS s last _(proj1(path_mapped _ _ _ _ M Visit))Exec))as K.
rewrite <-(f_equal globals Same:globals last=globals z),K;exact Cur. }
destruct(decide(kind=n2w 2))as[->|Diff].
- destruct(creation_cut en z child rec parent prev message result(proj1 M)Returned R A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Resume(proj1(Create message Link sn mid Path Eq K Ch Msg Body)))as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto.
- assert(OK:result<>Error)by(destruct Returned as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result OK R A Link Diff Run)
as(s & last & Visit & _ & Cur & _ & _ & _ & _ & Exec & Same & _).
exists s,last;auto. }
destruct(Yc12 en z child rec parent prev kind message result empty M A R Empty Link Returned Run Keep)
as(s & last & Visit & Ev & Cur & _ & _ & _ & _ & Switch & _).
refine(Yi6F en s child rec parent prev rest kind message
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower
(proj1 M)Visit Ev Cur Fc Gap Switch Out Full Resources Roots _).
intros -> sn mid Lex E K C Msg Eval.
exact(proj2(Create message Link sn mid(Yac _ _ _ _ Lex)E K C Msg Eval)).
Qed.
End QcMt.

Module Q6i.
Import Qad.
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
Import Qadd Qkh Qae7 QakH Q6g Qb9 QbpF Qa1b QY QT QU Qcz QZ Qap QaA6 QaE QQ QJ Qag QAv QakJ QeX QjA QmP QN Qaq Qbo QcC Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Q2r Q45 QaW.
Import QMf Qnt.
Import ListNotations.

Definition YaBz(en mid:T)child(rec parent prev:word 64)rest bs tx msg fence first:=
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory en a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\
YeG en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->YaJb en mid p).

Definition Yf75(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qcz.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) ->mapped x ->YD x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
Yb1 en x bs tx msg fence first ->Yau x ->YWk bs tx msg fence first x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
YeG x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,Yef en p b len ->
forall a,YA b len a ->memory y a=memory x a).

Lemma Yi6j(en mid:T)child(rec parent prev:word 64)rest message bs tx msg fence first:
scratchStart<=w2n rec ->mapped en ->YD en child ->YG child ->
Ycn en bs tx msg fence first((parent,prev)::rest) ->Yau en ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target) ->
Yf75 en mid child rec message bs tx msg fence first((parent,prev)::rest) ->
YaBz en mid child rec parent prev rest bs tx msg fence first.
Proof.
intros Low M A Fr(owns & R & Seg)Links Ret(target & Read & Above0 & Held)Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Yb9l en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb1 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8S en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YWk bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(YbLW en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))
(proj2 Safe(strlit "frame_mem_ptr")ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)Zero Code Len Addr Cell Msg Small Bound Pass
(YsY en x bs tx msg fence first owns _ _ R Step Links)Tgt Body MG D B)
as(Wy & Ky & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split;[intros q Above Off;rewrite Mem,(Wy q Above Off);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(Yiz y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.
End Q6i.

Module QaHE.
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
Import QaA Qku QzZ QaG2 QaTh Qa5L QdA Qas QY Qep QU QdI Qfq Qjq Qcz QcW Qap Qf7 Qcc QaE QaV QQ QbS QwM QJ Qac QaaV QcMt QtY Qmz QaTZ QbgM QaUK Q4w QaRk Q59 QZ6 Qi0 QxF QeX QaR QN Qbh QuE QnQ QcC Qae.
Import QXP QdX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qkh QZ QaeU.

Import Q6i.

Import QgD QaHy QalQ Qpa Qjq QuV Qabi QbgM Qa8l Qad.

Import QaR Qaq.

Import QaFi Q2r QasL Q45 Q6g Qb9 Qa1b Qas Qcj QY QT QU QOw QdI Q7q QAU QTF Qv2 Qap QaE Qoj Qj8 QQ Qac QakJ QaPu Qcwn QeX QjA Qi8 QN QcC.
Import QaP5 Qab5 Qae7.

Lemma Yf79(origin x y:T)bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
forall address,Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->YEC x tx log b len) ->
(exists owns,YZ x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->owns b len) ->
(exists e last,Yl e=Yl x /\witer journal_guard journal_body e last /\Yl y=Yl last) ->
YjD x y /\Yb1 x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->
forall q,YA b len q ->memory y q=memory x q).
Proof.
intros M Links Bounds address Live Sep Res(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Xe Links)Bounds Le W)as(_ & _ & High & Move & Groups).
split;[exact(Yn3 x e y(Ymc x e Xe)(Yn3 e last y High(Ymc last y Ye)))
|split].
- intros O U.
exact(Ya1 last y _ _ _ _ _ Ye O(Move O(Ya1 x e _ _ _ _ _ Xe O U))).
- exact(YgSY origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames
Xe Ye Live Res Groups Sep).
Qed.

Lemma Yf7w(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->scratchStart<=w2n rec ->Yau x ->
YbH bs tx log bo arr floor ->
Ycn x bs tx msg fence first((parent,prev)::rest) ->
YPB x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Yco,sn)=(None,y) ->
YaBz x y child rec parent prev rest bs tx msg fence first.
Proof.
intros M Low Links Bounds(owns & R & Seg) ((address & Live) & Sep)Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YaNQ sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(Yf79 x x y bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)
M Links Bounds address Live Sep
(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as((Words & Keys & _) & Move & Park).
split;[intros q Q _;apply Words;change(w2n Yy)with scratchStart;lia|].
split;[exact Keys|split;[intros O U;exists O;split;[exact(Move O U)|intros;assumption]|exact Park]].
Qed.

Theorem Yf7n(s en z h last t:T)child(rec parent prev:word 64)rest err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
scratchStart<=w2n rec ->Ycn s bs tx msg fence first((parent,prev)::rest) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
YPB s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
YaBz s t child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fr Act Empty Links Bounds Low(owns & R & Seg)Pre Run Caught Err Handler End((address & Live) & Sep).
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(Yahl s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).

destruct(Ybxi s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(Yf79 s h u bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)
Mh(Lh Links)Bounds address L(fun p r I b len Part=>MoveSep b len(Sep p r I b len Part))
(ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(Yarn h u Mh Restore))as(High & Move & Park).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

destruct(Yahl u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_ & Final & _ & Ct).
destruct(Yc4N s h u t child Fee High Change)as(Words & K0).
split;[intros q Q;apply Words;change(w2n Yy)with scratchStart;lia|].
split;[exact K0|split].
- intros O Q;exists O;split;[|intros;assumption].
exact(proj1(Yahl u t child bs tx msg fence first O Fr Change
(Move O(proj1(Yahl s h child bs tx msg fence first O Fr Fee Q))))).
- intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
Qed.

Import QauK QblT.
Theorem YcTB(start x mid ep en z:T)child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:
Yag2 en bs tx msg fence first ->Yau en ->mapped x ->YbL start x ->YaK x child rec((parent,prev)::rest) ->
payment_packet start bs tx msg fence first x ->
Yau x ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->
Yl mid=Yl x ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->mapped en ->
YZ en bs tx msg fence first owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcz.finish_body,en)=(result,z) ->Yaf result ->
(forall message,Yiq en rec parent prev(n2w 2)message ->forall sn mid,reached Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->
Qae7.returned_deposit en en mid child message ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
Ycn en bs tx msg fence first((parent,prev)::rest) ->
YPB en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
Yf75 en mid child rec message bs tx msg fence first((parent,prev)::rest)) ->
Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Frames LinksEn M Bank Chain(Full & Floor & Own & Order)Links Geo Storage Mid Call End Me Tables Cover Run Flow Create.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

pose proof(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above & Fr).
pose proof(proj1(proj1(proj1(YaJ _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaJ _ _ _ Sub)))). }
assert(Older:forall p r,List.In(p,r)rest ->YG p).
{ intros p r Old;exact(proj2(Ylf _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YPB x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low & State & Floor0 & Gap).
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(Yb8y x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(YbxM _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(Ybv5 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_ & _ & _ & _ & High & Transfer).
assert(Resources:Y37 en parent prev rest bs tx msg fence first).
{ refine(Yb5Z x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(YmX x en parent prev Before D0 G0 W0)as Packet.
pose proof(Ybcz start x child rec parent prev rest(proj1 Full)Chain)as Bk.
assert(Keep:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Parked:Yge en parent).
{ refine(proj1(Ycvg x en child parent prev rest(proj2(proj2(proj2(proj1 Ex))))
ltac:(lia)Bk _ _)).
- intros i I;apply Keep;cbn in I;lia.
- intros key I;apply(proj1(proj2 High));cbn in I|-*;tauto. }
pose proof(proj1(YaVa start x en child rec _ Bank Chain(Ycz _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_ & _ & (empty & Empty) & _).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(YaJ _ _ _ N)))as Fc.
refine(Yi6E en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet bytes owns lower result Me Ce(ex_intro _ empty WordEn)Fc ltac:(lia)
Parked Packet Resources Tables Cover Run Flow _).
intros message Link sn t Path Frame Kind Kid Msg Pre.
assert(Journal:YPB en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yb5Y x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
assert(Done:YaBz en t child rec parent prev rest bs tx msg fence first).
{ destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
- assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Frame:memory sn=memory en)).
destruct(YaqP Qcz.finish_body en sn t child message Path(proj1 Me)Kind Kid Msg Z Pre)
as(d & done & At & Kid0 & Name & F & Branch).
destruct Branch as[(rv & Body & Last)|(err & h & last & Body & Hit & Err & Caught & Handler & Last)].
+ assert(Ret:Qae7.returned_deposit en en t child message).
{ split;[exact Zero|exists d,done,rv;exact(conj At(conj Kid0(conj Name(conj(eq_trans F Frame)(conj Body Last))))) ]. }
pose proof(proj1(proj2 Ex))as(base & cap & top & _ & _ & Cursor & Limit & _).
refine(Yi6j en t child rec parent prev rest message bs tx msg fence first
(Ycz _ _ _ Ex)Me(proj1 Ce)Fc(proj1 Resources)LinksEn Ret _ _).
{ destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold YD in Active;rewrite(proj1 Ce)in Active;injection Active as <-.
rewrite(proj1(proj2 Ce))in Current;injection Current as <-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as <-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero). }
refine(Create message Link sn t Path Frame Kind Kid Msg Pre Ret Fc(Ycz _ _ _ Ex)
(proj1(proj2(proj1(YaJ _ _ _ N))))_(proj1 Resources)Journal).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Cursor|exact Limit].
+ exact(Yf7n en d done h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
Me Fc(proj1 Ce)WordEn LinksEn Geo(Ycz _ _ _ Ex) (proj1 Resources)
(eq_trans F Frame)Body Caught Err Handler Last Journal).
- exact(Yf7w en sn t child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Me(Ycz _ _ _ Ex)LinksEn Geo(proj1 Resources)Journal Frame Kind Kid Fail Pre). }
destruct Done as(Words & Keys & Pass & Park).
pose proof(proj1(proj2(proj1(YaJ _ _ _ N))))as Gap.
pose proof(YenU en t child rec Fc ltac:(lia)Words Keys)as Protected.
destruct(YaAM en sn t Me Frame Pre)as(Dom & Grow).
split.
- rewrite <-(proj1(proj2 Link));unfold Yj.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
pose proof(proj1(proj2 Fc))as Roof.
apply Words;[rewrite Yq by lia;lia|].
apply YJ6;[exact Fc|left;rewrite Yq by lia;lia].
- exact(conj Protected(YbFz en t child parent prev rest bs tx msg fence first
(Yck3 x en root stack child rec parent prev rest bs tx msg fence first N Packets High Transfer)
Protected Dom Grow Pass Park)).
Qed.
End QaHE.

Module QaR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QMf Qaa2.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YcTd(watch:word 64)(root:prog 64):=forall x fin hp len v,
reached root entry(Yh guestFn_set_code)x ->
YWk bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\Yau x ->memory fin watch=memory x watch.


Theorem Yi4M(last:state 64 F)child r(watch:word 64):
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
YD entry child ->YG child ->
(forall v,r=Some(panSem.Return v) ->Yb6e entry bs tx msg fence first child) ->
YcTd watch(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->reg entry /\Yau entry ->memory last watch=memory entry watch.
Proof.
intros M Owned Room Before Active ChildPlaced Targets Publish Run Flow Time Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(Ya6E entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(proj1(proj1 Init))as(hp & os & fs & ws0 & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YaON c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(YXx entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(Yadd entry c x child _ Fee Gl High)as(_ & Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YWk bs tx msg fence first x).
{ destruct(YbLW entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YEO entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaN _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(YgJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(YsY entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
pose proof(f_equal fst Back:memory done_=memory last)as End.
rewrite <-End,(f_equal memory Close:memory done_=memory y),Py.
apply(table_older_words _ _ _ _ Step);pose proof(Fits packet bytes Owned);lia.
- destruct(YgQH entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch)last child(Some(Exception tag err))M Owned Room ltac:(intros a ->;exact Before)Active ChildPlaced
ltac:(intros v H;discriminate H)Run Flow Time(proj1 Init))as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End Registration.

Import QaaV QsC Qc5 Qa3 Qao Qcz.

Lemma YcTe {F}(en:state 64 F)lower
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64):
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->
YcTd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Qcz.finish_body ->
YaOs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch.
Proof.
intros M Owned Room Before Publish site args x body ls rt r z At Here Enter call Body Flow Time Site R _.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
change(Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau call ->exists child,YD call child /\YG child /\
(forall v,r=Some(panSem.Return v) ->Yb6e call bs tx msg fence first child))in Site.
destruct(Site R)as(child & Active & Placed & Targets).
refine(Yi4M call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns z child r watch Mx Owned Room Before Active Placed Targets _ Body Flow Time R).
intros u v hp len rv Hit.
exact(Publish u v hp len rv(Yn _ _ _ _ _ _(YbQ _ _ _ _ _ _ _ _ _ Path Here Enter)Hit)).
Qed.
End QaR6.

Module QaNC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qas QT QX0 QU QbC Qiu Qan QQ Qab Q58 Qdp QJ QaW Q2p QaR6 Qub QcU Qb4s Qaa QN QIP QG Qad QcC Qae.
Import Qaq.
Open Scope N_scope.

Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YbH2(watch:word 64):=
forall call site fin hp ptr len value,
reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key /\Yb5 20 owns key) ->reached(Yh guestFn_set_code)call YiA site ->
Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->
Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
let top:=Yaa hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->
evaluate(YiA,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(Yag owns hp top) ->Yau site ->
memory fin watch=memory site watch.

Theorem Yb0L start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
w2n YF<=w2n watch ->(exists b n,owns b n /\YA b n watch) ->YbH2 watch ->
forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call ->
(exists key,Ya call(strlit "addr")key /\Yb5 20 owns key) ->
Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg call owns /\Yau call ->memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Before Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init & Links).
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & Fm & Mf & TopFit & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YdMb call fin hp len _ _ _ value Mc Ptr Max Len(Yabk start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=Yaa hp(n2w 32))in *.
assert(Group:reg site(Yag owns hp top)).
{ refine(YdR5 call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n YF)Mc Init Prefix Ptr H(Ymq _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yau site).
{ refine(YMx call site bs tx msg fence first hp top owns hp 0(w2n YF)
(proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound High). }
pose proof(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))
Small Range(proj1 Room)H Exec Cut' Group L)as Keep.
rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Before as(b & n & O & (Lo & Hi));pose proof(Fits b n O).
apply Mem;[exact Low|lia].
Qed.
End Hash.

Local Opaque evaluate Yi guestAst.

Theorem history_set_code_word {F}(start en:state 64 F)lower root
(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->
w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
w2n arr+128<=w2n watch ->(exists b n,protected b n /\YA b n watch) ->
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->
YbH2 root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->
YcTd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path(key & region & Address & Tgt & Size & Cover)Code Len Small Range Exec Cut((Rx & Catalog) & Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yp6 x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;apply Sub,Protect;exact H).
exact(Yb0L root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))Sponge Floor Arr ltac:(lia)ltac:(destruct Before as(b & l & O & C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)
x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
Qed.
End QaNC.

Module QY7.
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
Import QaA QgD QaCk QbM Qas QY QT QU QdI QbC QZ QaD QQ Qab Qdp QJ Qac QbW Qub QaNm QcU QabZ Qic QaLh Qie Qaq QaO Qad QaT QcC.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YaQa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbH bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yau s ->reg t /\Yau t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J & Cap) (Before & Bo & Arr & Tx & Floor)Member Off Slot Mut Query Tab K0 Value R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(YWF jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(After:w2n log+YH<=w2n tx)by lia.
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first h top owns log YH 0(proj1 R)Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Strong:Yadu en dst).
{ intros hp row H Eq Ready.
rewrite <-(Nm _(or_introl eq_refl))in Bs;rewrite <-(Nm _(or_intror(or_introl eq_refl)))in Ts.
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h0 & other & Heap & Cell & Live).
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(E:row=other)by(apply(Ya6 en hp hp row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(YeZa false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_ & RF & Cells).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
split.
{ apply(Yb8 fin t End).
exact(YbLY en fin bs tx msg fence first owns false spec dst key val v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ Ms Visit)T K V(proj1 Query)(proj2 Query)Exec). }
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QY7.

Module QaaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgD Qas QT QU QdI QbC Qiu QQ Qab QaPd Qdp QJ QaW QaNC QAv QY7 QaKj QcU Qic Qaa QN Qaq Qbo QaT QcC.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\Yau s).

Definition YV1:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root entry body x ->Ya x(strlit "addr")key ->Yb5 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
Good wide out /\memory out watch=memory x watch.

Lemma history_code_updates:
mapped entry ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbH bs tx log bo arr floor ->Ybt entry log ->
YTp root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n arr+128<=w2n b ->YA b l watch ->
YV1 ->
YbH2 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key & Address & OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yag owns hash top).
set(reg:=fun st:state 64 F=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\Yau x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yb6p site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R & W) & Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W).
- intros x((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(YgJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(YsY x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R & Prev) & Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y8E hash top hash 32 Al(Ymq _ _) (N.le_refl _)Fit a W). }
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YaQa x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y2W tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y2W;cbn[List.In];tauto)
ltac:(unfold Y2W;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(_ & JB & BA & _);destruct Cell;lia].
- intros body x out v Kind Visit K(R & Word0)Run;pose proof(YaN _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End QaaF.

Module Q0U.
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
Import QaA QgD QaCk QbM Qas QY QT QU QdI QbC QaD Qge QQ Qab Qbn QJ QbW Qb9A QAv Qub QcU QabZ Qic QckY Qh5 QaGw QaG Qaq QaO Qad Qbo QaT QcC.
Open Scope N_scope.

Import alignment.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Ycvt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbH bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
Yau s ->reg t /\Yau t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg M Base(J & Cap) (Before & Bo & Arr & Tx & Floor)Room Spec Mut Slot Tab Key R Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & Gbs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yd4 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Ybko del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|split;[exact(YsY s t bs tx msg fence first owns h h(proj1 R)Fr Links)|intros;now rewrite Mem]].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:YwP s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YH)by(apply Cover;left;left;unfold Ybp;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first h top owns log YH 0(proj1 R)H Next
(proj1 Span)ltac:(right;split;lia) (or_introl Own)Bs Txs Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ FitA Away;apply Older;lia. }
assert(Link:Yadu en dst).
{ intros hp0 row Heap Eq Ready.
rewrite <-Bs in Gbs;rewrite <-Txs in Ts.
destruct(proj1(proj2(L bs tx Gbs Ts))spec Spec)as(h0 & other & Heap0 & Cell & Live).
unfold Yo in Heap,Heap0;rewrite Heap in Heap0;injection Heap0 as <-.
assert(E:row=other)by(apply(Ya6 en hp0 hp0 row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(YdQ3 en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)
Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G & C & Words).
+ intros _ h0 row H0((_ & Sel) & _)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+ split;[exact(YfV last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
split.
{ apply(Yb8 last t Frame).
exact(YeRi en last bs tx msg fence first owns spec dst v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
L Spec Field(path_mapped _ _ _ _ M At)Arg Del). }
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Q0U.

Module Q1a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qf8 QbT Qas QT QaqP QU QbC Qch QQ Qab QJ Qblz QaNm QcU QN Qaq Qaz QaO QaT QcC.
Open Scope N_scope.
Local Abbreviation destroy := (Yh guestFn_destroy_storage).
Local Abbreviation mark := (Yh guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F)key:
code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.QaqP.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(Ygb ProofBatch0074.QaqP.YbPM(fun _=>false)ProofBatch0074.QaqP.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YbcF en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem Yc1A {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=YE bs in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
Yau s ->Yau t.
Proof.
intros key base reg M Cover Name At Init Run Links.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qf8.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(YZb en s tx(proj1 M)At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
refine(YbLY s t bs tx msg fence first owns false spec dst key(n2w 1)ret(proj1 Init)
ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)
Links ltac:(intro E;discriminate E)_ Cell(path_mapped _ _ _ _ M At)T Key V Fit _ Run).
- unfold tx_rows;cbn[List.In];tauto.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YA;rewrite(Ynn key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
End Q1a.

Module QccC.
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
Import alignment.
Import panLang.
Import QaA Qf8 QgD Qht Qas QY QT QP5 QdI QbC Qdl QZ QQ QVN Qab QaW Qac QAv Q0U Qub Q1a QcU Q0G Qic QVH Qaq Qaz QaO Qad Qbo QaT QAy QcC.
Import Qbpt Qbwv QaR Qh5 Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,((exists region size,owns region size /\YA region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->(reg t /\Yau t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J & Cap)Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qf8.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
assert(Above:w2n arr+128<=w2n watch).
{ destruct Watch as[(region & size & _ & (LoW & _) & L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s /\Yau s /\Yj s tx 32=Yj en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(YbKI en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R & W & Cell & Kept);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yb8 s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Ypw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd4 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(Ycyv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(Yc1A en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(Yczu en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjn u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yb8x u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMx u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+ destruct(YVF en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Ycvt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region & size & Held & Piece & _)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(Yczt en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia|lia].
Qed.
End QccC.

Module Qcl0.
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
Import alignment.
Import panLang.
Import QaA QgD Qas QT QDp QCT QU QdI QbC QQ Qab Qdp QJ QaW QAv QY7 QcU Qic QWd QIr Qad Qbo QaT QAy QcC.
Import Qaq Qac.
Import Qbpt Qbwv QaR Qh5 Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
forall watch,((exists region size,owns region size /\YA region size watch /\w2n arr+128<=w2n region) \/
scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yau u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\Yau v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->(reg t /\Yau t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J & Cap)Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\Yau s) /\memory s watch=memory en watch).
refine(Y1w en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 s z E W).
- intros s z Ms Data Dom Byte((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R & W) & Kept).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Ypw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd4 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(YyG en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(Yx3 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YaQa u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YVG tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YVG;cbn[List.In];tauto)
ltac:(unfold YVG;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region & size & Held & Piece & Above)|High].
* rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_ & JB & BA & _);destruct Piece;lia].
* destruct Geo as(Lo & Hi & Arr & Tx & _).
exact(eq_trans(Ybkc en u v bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept).
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qcl0.

Module QdHp.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qcp QgF QbR Qas QT Qdd QU Qbj0 Q8O QafO Qbr0 Qax QbC Qan Qap QbYX QaU QaE Qaj Qbk QQ Qcs QlO Qbt QQA QsQ Qab Qai Qdp QMG Qcf Qaf QJ QV8 QY4 QcU QhK Qaa QN QG QabN QdZ Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Parameters.
Import Qu5 Q9Y QTN.
Theorem Yi5j input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start getter en ->reached QG.entry_call start getter en ->
(exists fp sp,FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp) ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yaen en mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root(fp & sp & Fp & Sp & Le)Run Time Room Sub Addr Operand Init top Top.
rewrite Top in Sp;injection Sp as <-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Ce.
assert(M:mapped en)by exact(path_mapped _ _ _ _(conj C(YQ guestAst _ s0 D))Root).
split.
- intros a High Above.
assert(Order:YdS(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
exact(YgwU input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yewo en x _ Ce Order At)High Run Time Room Sub Addr Operand Init).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite Top;exact(YJO en mid top val M Top Run).
* apply(Ysn en mid _ Ce Run);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(Yarg en mid low val Ce A Run).
Qed.
End QdHp.

Module QaFV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qas Qm8 QT Qa2 QU QdI QbC Qan Qaj QQ Qab Qai Qdp QJ QccC Qcl0 QdHp QUl QVf Qu5 QcU Qaa QN QG Qaz QdZ QcC.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Definition YbfS {F}(x y:state 64 F):=
forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Definition YZw {F}(x:state 64 F)(watch:word 64):=
exists fp sp,FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp /\w2n sp<=w2n watch.

Lemma YfFI {F} b(x y:state 64 F)v:
b=Yh guestFn_modify_state_commit \/b=Yh guestFn_jset ->
code x=Yi ->evaluate(b,x)=(Some(panSem.Return v),y) ->YbfS x y.
Proof.
intros Kind C Run k I.
refine(YbD k _(Ybw k 14)b _ x y _ C Run).
destruct Kind as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybr s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\Yau s).

Definition Yf74:=
forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->
forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root entry body x ->Ya x(strlit "addr")key ->Yb5 20 wide key ->
Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->
YZw x watch ->Good wide out /\YbfS x out /\memory out watch=memory x watch.

End Updates.

Theorem Yi4h input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->Ybt entry log ->
YTp root ->Ygo start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall watch,scratchStart<=w2n watch ->
Yf74 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room watch High.
intros wide More body x out v key Kind Get Name Query(R & Prev)Run Time(fp & sp & Fp & Sp & Le & Top).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YlK root entry _ x log(proj1 M)Stable To J)as Names.
pose proof(YfFI _ x out v(or_introl eq_refl) (proj1(path_mapped _ _ _ _ M To))Run)as Keys.
refine((fun H:(_ /\memory out watch=memory x watch)=>conj(proj1 H)(conj Keys(proj2 H)))_).
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_intror High)_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(YoV input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(YlK root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_intror High)Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygo start(Yh guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y8t _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(Yi5j input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v key
D U P Nib Sponge Bl Arr Floor O To(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Le))))Run Time Room Sub Name Query R sp Sp)
as(Keep & Keys & _).
exact(conj Keys(Keep watch High Top)).
Qed.
End QaFV.

Module Qw2.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).

Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.


 
Definition YaCa f :=
bool_decide(f=strlit "set_retdata") || bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Lemma YeNC f:finish_allow f=true ->Yy4 f=finish_other ->
f<>strlit "state_restore" ->f<>strlit "create_finish" ->YaCa f=true.
Proof.
assert(Test:List.forallb(fun g=>match Yy4 g with
|finish_other=>bool_decide(g=strlit "state_restore") || bool_decide(g=strlit "create_finish") || YaCa g
|_=>true end)finish_names=true)by(vm_compute;reflexivity).
unfold finish_allow;rewrite List.existsb_exists;rewrite List.forallb_forall in Test.
intros(g & In & E)Class A B;apply bool_decide_spec in E;subst g.
specialize(Test f In);rewrite Class in Test.
apply orb_true_iff in Test as[T|T];[|exact T].
apply orb_true_iff in T as[T|T];apply bool_decide_spec in T;contradiction.
Qed.

Definition YeFq(en:state 64 HostMemory.HostMemory)lower :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->G call ->
match Yy4 f with
|finish_other=>YaCa f=true ->forall ev,YD x ev ->
if bool_decide(f=strlit "set_retdata")then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yb8D bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev
else if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
YeRg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~Yajv call ev ->YdLL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call
|finish_stack=>forall ev,YD x ev ->YbBo x ev
|finish_copy=>Ydvi x args
|_=>True end.

Lemma YjsO start pre a ep en lower:
mapped a ->Yl pre=Yl a ->YbL start pre ->
YjD a ep ->eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
mapped en ->YeFq en lower ->
YdLG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Ma Same Bank Protected Kind Entry M Sites.
pose proof(Yn3 pre a en(Ymc pre a(eq_sym Same))
(Yn3 a ep en Protected(Ymc ep en Entry)))as Through.
destruct(YWR start pre ep en Bank Kind Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _).
intros site f args x body ls rt r z Pick Lex Here Enter call Eval End Time.
destruct(YamQ en x site child rec parent(proj1 M)Act Cur Par Fc Fp Lex)as(ev & Ev & Fr).
pose proof(Sites site f args x body ls rt r z Pick Lex Here Enter Eval End Time)as Site.
unfold YM2;destruct(Yy4 f)eqn:Class;try exact Logic.I.
- intro R;exists ev;exact(conj Ev(conj Fr(Site R ev Ev))).
- exact Site.
- intros Diff No;pose proof(YeNC f Pick Class Diff No)as Allowed.
unfold Yabb.
pose proof(fun R=>Site R Allowed ev Ev)as S.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+ intros R;exists ev;exact(conj Ev(conj Fr(S R))).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Undo.
* intros Snap R;exact(S R Snap).
* unfold YaCa in Allowed;rewrite Ret,Undo in Allowed;cbn in Allowed;rewrite Allowed.
intros R;exists ev;exact(conj Ev(conj Fr(S R))).
Qed.

Definition Ygin(start s ep:state 64 HostMemory.HostMemory)lower :=
forall pre,live_history L s pre ->Yal Yap pre=true ->lower+1<=clock pre ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
YjD pre en ->mapped en ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
YeFq en lower /\Yce z.

Lemma YaWG start s a ep lower:
mapped s ->reached driver s Ybv a ->
YbH bs tx log bo arr floor ->
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,Ydx L s u lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first u frames) ->
Ydx L s a lower ->L a ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Ygin start s ep lower ->
Yass bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M At Geo Heads Stored Origin Live Epi Kind Inputs en r z Here Edge Entry Run End Time Ge.
destruct(Stored a Origin)as(frames & Head).
destruct Origin as(pre & Past & On & Cut & Same & Hist).
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Heads pre Hist On Cut)as Ready.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor
Ma Geo(proj2(proj1 Live))Head Epi)as(_ & Protected & _).
pose proof(Yn3 pre a en(Ymc pre a Same)
(Yn3 a ep en Protected(Ymc ep en Entry)))as Through.
pose proof(path_mapped _ _ _ _(YP _ _ _ _ Epi Ma)Here)as Men.
destruct(Inputs pre Hist On Cut Ready en r z Here Edge Entry Through Men Run End Time Ge)as(Writers & Stack).
exact(conj(YjsO start pre a ep en lower Ma(eq_sym Same) (proj1(proj1 Ready))Protected Kind Entry Men Writers)Stack).
Qed.
End Driver.
End Qw2.

Module QbHI.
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

Import QadF QaeN Q8r.
Import mlstring.
Import ListNotations.

Lemma YfXm {F}(ds a b c:state 64 F)parent ev:
mapped ds ->YD ds parent ->YG parent ->Yj ds parent 216=panSem.Word(n2w 0) ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(YS6,a)=(None,b) ->evaluate(Yo2,b)=(None,c) ->
YD c ev ->Yj c ev 216=panSem.Word(n2w 0).
Proof.
intros M A Fr Zero Roll Keep Merge Refund Ev.
assert(Acc:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YP _ _ _ _ Roll M)as Ma.
pose proof(pre_keys Yht _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys Ynh _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(Yba5 a c parent None(proj1 Ma)(YHb _ _ _ Ka A)Fr Acc)as Pc.
pose proof(YHb _ _ _(YanD _ _ _ Ka Kc)A)as E.
unfold YD in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Pc 216 ltac:(cbn;tauto)),(Keep 216 ltac:(cbn;tauto));exact Zero.
Qed.

 
Lemma YeLL {F}(fin x:state 64 F)site args rec parent ev:
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
Yj fin rec 0=panSem.Word parent ->YG parent ->
Yj fin parent 216=panSem.Word(n2w 0) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
lreach(Yh guestFn_finish_child)fin site x ->YJ site(strlit "set_retdata")args ->
YD x ev ->args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yj x ev 216=panSem.Word(n2w 0).
Proof.
intros M Cur Word Fr Zero Roll Merge Creation CRoll At Here Ev Nonliteral.
destruct(YcQt fin x site args At Here)as[Kind|(ds & Pds & Mem & EvF & Keys & Pre)].
- destruct(Ydvs fin x site args At Here Kind)as(sn & mid & ds & v & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Pre).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & -> & Hq)].
+ pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
refine(YfXm(set_var(strlit "empty")v ds)a b c parent ev
(conj(proj1 Ms)(proj2 Ms)) (F7 rec parent Cur Word)Fr _ Ea(CRoll ds v a F5 Ea)Eb Ec Ev).
change(Yj ds parent 216=panSem.Word(n2w 0));unfold Yj;rewrite F6;exact(Creation sn mid F1 F2 F3 F4).
+ rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_ & <-);contradiction.
- pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Z:Yj ds parent 216=panSem.Word(n2w 0))by(unfold Yj;rewrite Mem;exact Zero).
destruct Pre as[(a & b & c & Ea & Eb & Ec & -> & Hq)|(a & Ea & Pa & -> & Hq)].
+ exact(YfXm ds a b c parent ev Md(EvF rec parent Cur Word)Fr Z Ea(Roll ds a Pds Mem Ea)Eb Ec Ev).
+ pose proof(pre_keys Yc0 _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YHb ds a parent Ka(EvF rec parent Cur Word))as E.
unfold YD in E,Ev;rewrite E in Ev;injection Ev as <-.
rewrite(Merge ds a Pds Mem Ea 216 ltac:(cbn;tauto));exact Z.
Qed.
End QbHI.

Module QccD.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import extra.
Import QmL QacM QFK Qqk Qbg QHg QbL QgW.
Local Opaque guestAst.
Lemma YgYa(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args:
YDX fin child rec parent prev ->
lreach Qcz.finish_body fin site x ->YJ site(strlit "rollback_child_access")args ->
extra.OPT_MMAP(eval x)args=Some[ValWord child] /\Ypb x child /\
YD x parent /\(memory x=memory fin \/exists sn mid,
lreach Qcz.finish_body fin Yco sn /\Yl sn=Yl fin /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(Yco,sn)=(None,mid) /\memory x=memory mid).
Proof.
intros Facts At Here.
destruct Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
rename H1 into M,H2 into Ev,H36 into ReadyFin,H37 into ReadyC.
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
refine(conj Args(conj Rx(conj(F7 rec parent H3 H5)(or_intror _))));exists sn,mid;auto.
- rewrite Hq in Here;unfold Yht,Y2v in Here;destruct Here as(_ & <-).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YRP fin ds Pds),Ev;reflexivity).
assert(Rd:Ypb ds child)by(apply(Y6w fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Pds))|exact ReadyFin]).
exact(conj Args(conj Rd(conj(EvF rec parent H3 H5)(or_introl Mem)))).

Qed.

Lemma Ye2G(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt:
YDX fin child rec parent prev ->
lreach Qcz.finish_body fin site x ->YJ site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
Ya call(strlit "child")child /\YD x parent /\
exists hp ac sk,YeH call hp child ac sk /\w2n hp<=w2n child.
Proof.
intros Facts At Here Enter call Diff.
destruct(YgYa fin x child rec parent prev site args Facts At Here)as(Args & Ready & Active & _).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct Enter as(vs & A0 & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & ->).
rewrite A0 in Args;injection Args as Hm;subst m.
assert(Ch:Ya call(strlit "child")child)by exact Lm.
refine(conj Ch(conj Active _)).
destruct(Y6w x call child eq_refl eq_refl eq_refl Ready)as[Snap|Rows];[|exact Rows].
exfalso;apply Diff;exists child;exact(conj Ch Snap).
Qed.
End QccD.

Module Qa5W.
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

Import Qbf Qa9 Qbb Qbm Qcq QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QhX.
Import QakC QdL QOr QanY QiI QdJ QcV.
Import QdU.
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
Import alignment.
Import Qc4 QaA QfR QTB QbM Qas QiI QgC QT Qa2 QU QdJ QzN QuV QhX Qr3 Qj8 QQ QuG QakT Qac QaXc QbN6 QbSK QME QcU Qjo Qmy Qi8 QaR QN Qaq Qar Qad Qa4.
Import Qd2 QlH QF9.
Import Qbx QdU Qalx QlT QaG QjS QdI Qaz Qae.
Import Qkh QaD.
Import QbW Qcb QjG QZs.

Import Qgp QmO Qjj.
Open Scope N_scope.
 
Theorem YbrU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->

YpX s dir ceiling more others zs ix ->
(forall b len,Yea s hp dir more others zs b len \/YV ix b len ->
forall a,YA b len a ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)Cold Stop Grow Accounts Key Dom Byte(m & Alt & AltLimit & Id & Live)Keep.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }

pose proof(proj1 Alt)as A;unfold Yo in A;rewrite Ptr in A;injection A as <-.
assert(ix=index).
{ refine(Ya6 s hp hp ix index(YaO _ _ _ Live)
(YaO _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YcTw parts records others zones)as Shrink.
set(common:=fun v=>records v /\others v).
pose proof(Ya4X s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,Yea s hp dir parts common zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YvN s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
pose proof(YoN s t hp top dir parts parts common zones Both M Dom Byte Stop Grow(or_introl eq_refl)Accounts Pieces)as Dt.
exists top,parts,common,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact(Yki s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(Yanz s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Cold;right;left.
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.

* split;[intros r I b len P;exact(Shrink b len(Sep r I b len P))|].
split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(Yanz s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split;[exact Apart|split;[exact Scratch|split]].
++ intros b len P;exact(Shrink b len(Safe b len P)).
++ split.
** destruct Floor as(L & R & Z);split;[exact L|split].
--- intros ad[AA _];exact(R ad AA).
--- intros ad k b len[AA _];exact(Z ad k b len AA).
** split;[exact(N.le_trans _ _ _ Bound Grow)|split].
--- destruct Regions as(C & D & E & G & I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
--- exact(conj(Shrink _ _ Registered)IndexAway).
Qed.
End Qa5W.

Module Qc7m.
Import QU Qap QgW Qcj Qae.
Import QmO Qa5W QaD.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY QT Qa2 QZ QdL QQ Qbf9 QaH QbW Q63 QcU QakC QN Qaq Qar Qay QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import QaOL.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem YiSU z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Ya call(strlit "child")ch ->YG ch ->
YeH call h ch ac sk ->Ybf call ch msg ->
YeO dir lo ceiling owns call ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call /\Yau call ->reg z /\Yau z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p & parts & records & zones & ix & Ptr & Frozen & Span)Run((Tables & Catalog) & Prev).
destruct(YaQ YI(Yh guestFn_rollback_child_access)call)as(k & Work).
destruct(YagV call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbD key _(Ybw key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[split;[exact Post|]|exact(YgCj call z bs tx msg fence first hp old fresh[ac;sk]owns Layout Cold Keys Dom Byte Prev)].
pose proof(proj1 Layout)as HP;unfold Yo in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(YbrU call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yo;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qc7m.

Module QdHq.
Import Qc5.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import extra.
Import QmL QacM QFK Qqk Qbg QHg QbL QgW.
Local Opaque guestAst.

Import QccD Qc7m Qcj QgW.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Theorem Yi6k(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:
YDX fin child rec parent prev ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Ybf fin child msg ->
lreach Qcz.finish_body fin site x ->YJ site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->G call ->
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
(forall sn mid,lreach Qcz.finish_body fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
memory x=memory mid ->Ybf mid child msg) ->
YeO dir(w2n arr+128) (w2n tx)owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid /\YG kid /\
YeH call h kid ac sk /\Ybf call kid msg /\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Creation Reads.
destruct(Ye2G fin x child rec parent prev site args body ls rt Facts At Here Enter Diff)as(Ch & _ & h & ac & sk & Rows & _).
destruct(YgYa fin x child rec parent prev site args Facts At Here)as(_ & _ & _ & Source).
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & _ & _ & _ & _ & Fr & _).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(L:Ybf call child msg).
{ destruct Source as[Same|(sn & mid & Path & Eq & Local & Run & Same)].
- exact(Ym7 fin call child msg Same Links).
- exact(Ym7 mid call child msg Same(Creation sn mid Path Eq Local Run Same)). }
split;[exact Bs|split;[exact Tx|split;[exact Msg|]]].
exists child,h,ac,sk;split;[exact Ch|split;[exact Fr|split;[exact Rows|split;[exact L|]]]].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcG x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(YiSU call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch Fr Rows L Reads Body R).
Qed.
End Rollback.
End QdHq.

Module QcMu.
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

 
Lemma Ye2B {F}(e u:state 64 F)q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "rollback_child_access")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e YdO ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
Yj u child 160<>panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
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

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YRP e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:Ya y(strlit "child")child)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(Ykx 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(Ykx 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(Ym5 _ _ _ _(QU.Ybc y _ _(n2w 160)K)E)as W
end.
intro Zero;unfold Yj in Zero;rewrite Zero in W;injection W as <-.
injection ATest as <-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(Yfo _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yfo _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QcMu.

Module Qarx.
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
Import QapL QapM QabQ QapJ Q8i QadU Qas Qcj QFK QY QT Qyl QWy QU QBk QZ Qap QaE QbQ Qm4 Qpb QQ Qqk QaH QN Qay Qbh QgS QKb QV2 QRe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Import Qcd QA6 QQd QgW Qac.
Theorem YfMf {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
YxA u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yht,u)=(None,z) ->source_work YI Yht u=Some k ->
Yd0 z parent previous bs pl rows n bo arr tx log builder msg fence first /\
YxA z parent bs pl rows n bo arr tx log builder msg fence first /\
forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros(_ & (ev & rec & a & b & Fc & _ & _ & (Ev & _) & _ & (floor & Rows) & Links) & _)
Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YeH u floor child a b).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u floor a Mem Dom Byte Ra)(conj(Yhs s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Ym7 s u child msg Mem Links)as Lu.
destruct(YfBw u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first
M Name Fc Fp Ru Lu Active Valid Call)as(Post & Vz).
split;[exact Post|split;[exact Vz|]].
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp & old & fresh & warm & L).
destruct(YfBv u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
M Name Fc Ru Lu L Call W)as(_ & _ & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.

Theorem Yi48(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(YfMf s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia & Va & High).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Word:forall q,scratchStart<=w2n q ->YzZ parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YKC a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(YdSw bs pl rows n bo arr tx log builder msg fence first c t Yy8 parent previous r
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Pay.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,YG p -> spendable a p=spendable u p).
{ intros p(Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybh,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(YesI a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qarx.

Module QarV.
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
Import Qas Qcj QY QU Qm5 QZ Qap QaE Qoj QbQ QaL Qm4 Qpb QQd QQ QabL QwA Qqk Qams QaH QwM QJ QbA Q2N QN QQ9 Qay Qet Q8r Qvk QV2 QcGv QRe.
Import Qarx.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yi5K {F}(s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n child+280<=w2n parent ->
Ycup u parent bs pl rows n bo arr tx log builder msg fence first ->
Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(None,v) ->
w2n child+280<=w2n previous ->Yab s parent ->
Ywl v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero & _ & Win).
assert(Valid:YxA u parent bs pl rows n bo arr tx log builder msg fence first)
by(left;unfold Yj;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yht \/f=Yc0) ->evaluate(f,u)=(None,z) ->
Yd0 z parent previous bs pl rows n bo arr tx log builder msg fence first /\
YxA z parent bs pl rows n bo arr tx log builder msg fence first /\YbvO u z parent).
{ intros f z Case Run.
assert(Post:Yd0 z parent previous bs pl rows n bo arr tx log builder msg fence first /\
YxA z parent bs pl rows n bo arr tx log builder msg fence first /\
(forall i,Ymm i ->Yj z parent i=Yj u parent i)).
{ destruct Case as[->| ->].
- destruct(YaQ YI Yht u)as(k & W).
destruct(YfMf s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz & Vz & High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yj;rewrite Mem;apply High;destruct Off as[->|[->| ->]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp & old & fresh & warm & L).
destruct(Yc0x u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
M Fr Above Name(proj1 Active)L(Sites _ _ _ _ L)Run)as(top & _ & New & St & Fields & _).
pose proof(conj St(proj2 New))as Iz.
split;[exact Iz|split].
+ left;rewrite Fields by(unfold Yzi;cbn;tauto);unfold Yj;rewrite Mem;exact Zero.
+ intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold Yzi;cbn;tauto. }
destruct Post as(Iz & Vz & B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(Yio u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(YeJn u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields & Transfer).
assert(Pair:Yd0 v parent previous bs pl rows n bo arr tx log builder msg fence first /\YxA v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yfg2 p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A & B & _);auto. }
destruct Pair as(((Ev & Cur & Emp & StackP) & Handles) & Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ylc key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YcHI v parent previous(Y8(memory s)rec 80) (Y8(memory s)rec 72)
(YP _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,Y8;unfold Yj in Fields.
rewrite !Fields by(unfold Ymm;auto);rewrite Mem.
destruct Original as(fp & Fp & Lo & Room & End).
destruct Joint as(_ & (e & rr & aa & ak & _ & _ & _ & (Ac & _ & _ & Stack0) & _) & _).
unfold YD in Ac,Ch;rewrite Ch in Ac;injection Ac as <-.
destruct Stack0 as(base & sp & cap & cursor & top & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _ & Ct & Bound).
rewrite Fp in Fc;injection Fc as <-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yj in Fields;rewrite Fields by(unfold Ymm;auto);rewrite Mem;exact Fit.
Qed.
End QarV.

Module QarW.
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
Import QaoQ QapM Q8i QadU Q9E Qas QY Qyl QU QBk QuS Qm5 Qap Qf7 Qm4 QQd QQ QwA Qams QTV QeX QN QgS Q8r.
Import QaqT Qai0 QTm Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yf8a(u v:state 64 HostMemory.HostMemory)child parent previous o tail
bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->
((tail=YtA /\Yj u parent 216=Word(n2w 0)) \/tail=YHC) ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
Ycup u parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Seq Yc0 tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(YoZ Yc0 tail _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
destruct(Yc0x u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top & _ & New & St & Fields & _).
assert(Ic:Yd0 c parent previous bs pl rows n bo arr tx log builder msg fence first)
by exact(conj St(proj2 New)).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(Yfb6 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> & Zero)| ->].
- assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold Yzi;cbn;tauto);exact Zero).
destruct(YdSw bs pl rows n bo arr tx log builder msg fence first c v YtA parent previous o
(or_intror eq_refl) (YP _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(_ & Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o(YP _ _ _ _ Succ Mu)
Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,Ybh in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QarW.

Module QaqC.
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
Import QlB.
Lemma YgRM {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YI3 s bs tx msg ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya0 s child rec ->Yab s child ->Ybf s child msg ->
Yez bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables(Cache & Idx & Aa & Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
split.
{ refine(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Tables _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
exists bs,tx;auto. }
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
assert(Apart:a<>b)by(intro Same;subst b;change(Yas a=20)in Wa;change(Yas a=52)in Wb;lia).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB(fun E=>Apart(Ya6 s hp hp a b RA RB E)))
(conj(Y55 s hp a child RA Floor)(Y55 s hp b child RB Floor))))))).
Qed.
End QaqC.

Module QaON.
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
Import QaA QgD QbJC Qpa Qas QY Qep QU QdI QQO Qv2 QuV QaKA QaD Qdf QrK Qj8 QQ Qac Qi0 QHP Qi8 QN QaO QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yi6N {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->Yqj w u bs tx msg.
Proof.
intros builder Mw LiveW Guard Nz B.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
refine(YyU w fin u bs tx msg _(Yx8 fin u bs tx msg FrU)).
intro R.
refine(Yecm w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
+ left;exists off;split;[cbn in I|-*;tauto|unfold Yj;rewrite Mem;exact Sl].
+ pose proof LiveW as(_ & _ & _ & _ & (hp1 & outer1 & members1 & _ & _ & Id & (_ & Slot & _) & _) & _).
left;exists 32;split;[cbn;auto|unfold Yj;rewrite Mem,Eq,<-Id;exact(proj2 Slot)].
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval].
Qed.

Theorem Yf8j {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
Yqj en last bs tx msg.
Proof.
intros builder M Links(Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv)W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
enough(H:mapped last /\Yqj en last bs tx msg)by exact(proj2 H).
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(Yx8 en en bs tx msg eq_refl)).
- destruct IH as(Mw & Prev).
pose proof(Yak2 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YP _ _ _ _ B Mw)|].
exact(YyU en w u bs tx msg Prev
(Yi6N w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Live Guard Nz B)).
Qed.

Lemma Yf7v {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbH bs tx log bo arr floor ->Yau x ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qep.epilogue_call,x)=(None,ep) ->
Yqj x ep bs tx msg.
Proof.
intros M Bounds Links H Run.
destruct(Y7I x ep(proj1 M)Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(Yx8 x ep bs tx msg Eq). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
refine(YyU x e ep bs tx msg(Yx8 x e bs tx msg Fe)
(YyU e last ep bs tx msg _(Yx8 last ep bs tx msg Fl))).
exact(Yf8j e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Fe Links)Bounds
(Y6v x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W).
Qed.
End QaON.

Module Qacw.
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
Import QalQ QasL QaXU Qafz Qb9 QGm Qpa Q9E Qbwn Qcj QGv QiR QZ Qak QbQ QaL Qpb QKc QlT QTV Qcf QTj QjA QaG QoJ Qvk.
Import QaA Qku QzZ QaG2 QaTh Qa5L QdA Qas QY Qep QU QdI Qfq Qjq Qcz QcW Qap Qf7 Qcc QaE QaV QQ QbS QwM QJ Qac QaaV QcMt QtY Qmz QaTZ QbgM QaUK Q4w QaRk Q59 QZ6 Qi0 QxF QeX QaR QN Qbh QuE QnQ QcC Qae.
Import QXP QdX.
Import QgD Qada QuO QlB QaqC QaON QaGD QTz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition Ydzv(s:state 64 F):Prop:=
Yez bs pl rows n bo arr tx log builder msg fence first s /\
exists child rec parent previous kind message,
Ya0 s child rec /\Yiq s rec parent previous kind message /\
w2n child+280<=w2n parent /\YSJ s parent /\YG parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
Yab s parent /\holds(suspended_output parent rec)(memory s) /\
Ycn s bs tx msg fence first[(parent,previous)] /\Ycp s parent previous /\
Yjs s bs tx msg fence first parent.

End ParkedReturn.

Theorem YcTv(start x mid ep en:T)child rec parent prev rest kind message
bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YbL start x ->
Yq9 x en child rec parent prev kind message rest ->
payment_packet start bs tx msg fence first x ->
receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->
Yl mid=Yl x ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
holds(suspended_output parent rec)(memory x) ->
YPB en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first /\
Ydzv bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Bank(Chain & _ & _ & Fc & Rlo & Ord & Ahead & Fr & Room & _ & _ & Lk)
(Full & Floor & Own & Order) (Tables & _ & _ & _ & Warm & Core & Links & _)Geo Storage Mid Call End Out.
set(builder:=BuilderKeyBuffer buf)in *.
assert(MidM:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
pose proof(Yf7v mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
MidM Geo(Yb8 x mid Mid Links)
(YiB _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Mid Storage)Call)as Rep.
pose proof(YyU x mid en bs tx msg(Yx8 x mid _ _ _ Mid)
(YyU mid ep en bs tx msg Rep(Yx8 ep en _ _ _ End)))as Replay.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _ & _ & ActiveBuf & fp & Fm & Buf).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.

assert(Above:w2n child+280<=w2n parent)by lia.
assert(Low:scratchStart<=w2n prev)by lia.
assert(Older:forall p r,List.In(p,r)rest ->YG p).
{ intros p r Old;exact(proj2(Ylf _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YPB x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_ & _ & _ & address & lo & prior & Low0 & State & Floor0 & Gap).
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(Yb8y x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+ refine(YbxM _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
split.
{ assert(All:YPB en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yb5Y x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor
M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)]. }
destruct All as(Live & Sep);split;[exact Live|].
intros p q[Hit|[]];exact(Sep p q(or_introl Hit)). }
destruct(Ybv5 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_ & _ & Pres & _ & High & Transfer).
assert(Resources:Y37 en parent prev rest bs tx msg fence first).
{ refine(Yb5Z x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as <- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & MorePackets & _) & _) & _);exact MorePackets. }
pose proof Transfer as(_ & (D0 & G0 & W0 & _) & _).
pose proof(YmX x en parent prev Before D0 G0 W0)as Packet.
destruct Resources as(C0 & Logs).
assert(C:Ycn en bs tx msg fence first[(parent,prev)]).
{ refine(YbxM _ _ _ _ _ _ _ _ C0 _);intros p[Hit|[]];left;exact Hit. }
pose proof(Ybcz start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj1 Ex)as(Act & Cur & (ew & Empty) & Pl).
pose proof(proj1(Ycvg x x child parent prev rest Pl ltac:(lia)Bk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(YdLc x fp child rec parent prev rest Fm Buf)as PB.
pose proof High as(Hi & Keys & _).
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fc as(_ & Roof & _);lia).
assert(St:Ya0 en child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaC1 x en child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Jx:Yez bs pl rows n bo arr tx log builder msg fence first x).
{ split;[exact(Yiw x _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)|].
split;[exact Warm|exists child,rec;exact(conj Fc(conj Ord(conj(proj1 Ex)ActiveBuf)))]. }
destruct(Replay(YPm x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads & Cells).
assert(Active:Ybf x child msg).
{ destruct Jx as(_ & (ev0 & r0 & a & b & _ & _ & _ & (Ev & _) & _ & _ & ChildLinks) & _).
unfold YD in Ev,Act;rewrite Act in Ev;now injection Ev as <-. }
split.
- exact(YgRM en child rec bs pl rows n bo arr tx log builder msg fence first
(Pres(YR bs pl rows n bo arr tx log builder fence first)Tables)Reads Fc Rlo Ord St
(YbL5 x en child rec Hi Keys4 Fc Rlo Top ActiveBuf)
(Yc58 x en child msg Fc High Cells Active)).
- exists child,rec,parent,prev,kind,message.
refine(conj St(conj Lk(conj Above(conj _(conj Fr(conj Low(conj Room(conj _(conj _(conj C(conj Packet Logs))))))))))).
+ apply Yfch;exact(YaC1 x en parent rec Hi Keys4 Fr Rlo Top PlP).
+ exact(YbL5 x en parent rec Hi Keys4 Fr Rlo Top PB).
+ exact(YdbV x en parent rec Hi Fr Rlo Top Out).
Qed.

Lemma YgBy {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent prev:
YG parent ->Ycp en parent prev ->
Ycn en bs tx msg fence first[(parent,prev)] ->
Yjs en bs tx msg fence first parent ->
YHP en parent bs pl rows n bo arr tx log builder msg fence first /\Yt2 en parent fence.
Proof.
intros Fr Packet C Logs.
pose proof C as(owns & (hp & os & fs & ws & _ & _ & Limit & _ & _ & FM & MF & FH & _) & _).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
exact(Yad8 en bs pl rows n bo arr tx log builder msg fence first parent prev Fr Packet FM FS Logs).
Qed.
End Qacw.

Module QarX.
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
Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qas QY Qcz Qf7 QaE QbQ Qm4 QQ QKc QalU QOg Qams QTV Qac QarV QarW Qni QeX QN QdO Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA Qap Qow QU QbA QQ9 Qpb Qcf QaL Qvk QTm Qai0 QaqU Qapt.
Import Qgf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yf7l(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent previous :=
let builder:=BuilderKeyBuffer buf in
Yee s bs pl rows n bo arr tx log builder msg fence first /\
Ya0 s child rec /\w2n child+280<=w2n previous /\
YSJ s parent /\YG parent /\
scratchStart<=w2n previous /\w2n previous+104<=w2n parent /\
Yab s parent /\holds(suspended_output parent rec)(memory s) /\
Ycn s bs tx msg fence first[(parent,previous)] /\Ycp s parent previous /\
YHP s parent bs pl rows n bo arr tx log builder msg fence first /\Yt2 s parent fence.

Lemma Yeyx(s u v:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent previous arm o:
Yf7l s bs pl rows n bo arr tx log buf msg fence first child rec parent previous ->
((arm=Yji \/arm=YkE) ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s) ->
YkO s parent previous ->mapped u ->Ya u(strlit "child")child ->
Yl u=Yl(Ye2 s parent previous) ->
(arm=Yji \/arm=YkE \/arm=Yyw) ->
evaluate(arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
spendable v parent<=spendable s parent+spendable s child /\
((arm=Yji \/arm=YkE) ->
Ya u(strlit "out_start")(Y8(memory s)rec 72) ->
Ya u(strlit "out_size")(Y8(memory s)rec 80) ->o=None ->
Ywl v scratchStart(w2n previous)).
Proof.
intros(Handles & Stack & Ahead & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Logs & Floor)
Joint Bank Mu Ch Frame Cases Arm Ok.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved Handles)). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as Lu.
assert(Site:Qams.Ycup u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm Layout.
refine(Yb7f u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Lu Fu hp old fresh warm Layout(fun _=>False)_ _ _ _ _).
- intros q Hit;left;now left.
- intros q[].
- intros l d k T U0 V0 W X q[].
- intros base len Seg q[]. }
assert(BankU:YkO u parent previous).
{ apply(Yyu s u parent previous);[intros;unfold Yj;now rewrite Mem|exact Bank]. }
split.
2:{ intros Which Off Size Eq;subst o;exact(Yi5K s u v child parent previous rec arm bs pl rows n bo arr tx log buf msg fence first
(Joint Which) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu SO View Above Site Off Size Which Arm Ahead Buf). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
replace(spendable s parent+spendable s child)with(spendable u parent+spendable u child)
by(unfold spendable,Ybh,Yj;now rewrite Mem).
destruct Cases as[->|[->| ->]].
+ exact(Yi48 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
(Joint(or_introl eq_refl)) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu BankU Zero View Arm Ok Above).
+ exact(Yf8a u v child parent previous o YtA bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU(or_introl(conj eq_refl Zero))Cu Pu Lu Fu Site Arm Ok).
+ rewrite create_success_structure in Arm.
exact(Yf8a u v child parent previous o YHC bs pl rows n bo arr tx log buf msg fence first
Mu Fr Low Gap Above Ch Iu BankU(or_intror eq_refl)Cu Pu Lu Fu Site Arm Ok).
Qed.

Theorem Yi5I(before s t:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent previous kind message rest result:
Yq9 before s child rec parent previous kind message rest ->
kind<>n2w 2 ->YkO s parent previous ->mapped s ->
Ydzv bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Pk & Reserve).
destruct(YgBy s bs pl rows n bo arr tx log builder msg fence first p0 prev Fr Pk Chain Reserve)as(Logs & Floor).
pose proof Stack as(Ev0 & Cur0 & _);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(Credit:=fun z:S=>spendable z parent<=spendable s parent+spendable s child).
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(Credit(Yl t));rewrite <-End;change(Credit last).
refine(YdGO parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
- intros x y Same;unfold Credit,spendable,Ybh;rewrite !Same by(cbn;tauto);auto.
- intros p v o Which J Arm Ok.
destruct(Yeyx s u v bs pl rows n bo arr tx log buf msg fence first child rec parent previous p o
(conj(proj1 Joint)(conj Stack(conj Ahead(conj Saved(conj Fr(conj Low(conj Gap(conj Buf(conj SO(conj Chain(conj Pk(conj Logs Floor))))))))))))
(fun _=>Joint)Bank Mu Ch Frame ltac:(tauto)Arm Ok)as(Pay & Range).
exact(conj Pay(Range Which Off Size)).
Qed.
End QarX.

Module QaFK.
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
Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qas QY Qcz Qf7 QaE QbQ Qm4 QQ QKc QalU QOg Qams QTV Qac QarV QarW Qni QeX QN QdO Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA Qap Qow QU QbA QQ9 Qpb Qcf QaL Qvk QTm Qai0 QaqU Qapt.
Import QJ QarX QapI Qjq QalV QbZ Qab.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QZ QaA QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YbFA(s mid:S)bs tx msg child :=
Yqj s mid bs tx msg \/
(Yj mid child 160=panSem.Word(n2w 0) /\Yau mid /\w2n(YE bs)+59<=w2n tx).

Definition YcTh(s:S)bs tx msg fence first child rec parent prev message cut :=
forall sn mid,reached Qcz.finish_body s Yco sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->cut<=clock mid ->
YaBz s mid child rec parent prev[]bs tx msg fence first /\
YbFA s mid bs tx msg child /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Definition Yf7q(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut :=
forall sn mid,reached Qcz.finish_body s Yco sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->cut<=clock mid ->
Yj mid rec 8=panSem.Word prev /\YkO mid parent prev /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first mid) /\
Yf7l mid bs pl rows n bo arr tx log buf msg fence first child rec parent prev /\
spendable mid parent+spendable mid child<=spendable s parent+spendable s child.

Lemma Yi4L(before s:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest cut:
Yq9 before s child rec parent prev(n2w 2)message rest ->mapped s ->YkO s parent prev ->
Ydzv bs pl rows n bo arr tx log buf msg fence first s ->
YcTh s bs tx msg fence first child rec parent prev message cut ->
Yf7q s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut.
Proof.
intros(_ & _ & _ & Fc & Rlo & Rhi & Ahead & _ & _ & A & R & EnLink)M Bank
(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Buf & SO & Chain & Full & Log)
Effect sn mid Path Eq Knd Ch Msg Body Time.
destruct(Effect sn mid Path Eq Knd Ch Msg Body Time)as((Keep & Keys & Regions & Park) & Replay & Paid).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
pose proof(Y0f s mid bs tx msg fence first Regions)as Pres.
destruct(YaAM s sn mid M Eq Body)as(D & Mono).
assert(Packets:forall p r,List.In(p,r)[(parent,prev)] ->
YG p /\w2n child+280<=w2n r /\Ycp s p r).
{ intros p r[Hit|[]];injection Hit as <- <-;auto. }
destruct(YbFz s mid child parent prev[]bs tx msg fence first Packets
(YenU s mid child rec Fc ltac:(lia)Keep Keys)D Mono Regions Park)
as((_ & (_ & _ & K & _) & _) & _).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,List.In i[8;16;24;32;40;168;176;232] ->
memory mid(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;destruct Fc as(L & H & _).
assert(B:i<=232)by(cbn in I;lia).
apply Keep;[rewrite Yq by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in I,J;rewrite !Yq in Q by lia;lia. }
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a ltac:(lia)(YJ6 child a Fc(or_intror L)))).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- destruct Pl as(base & sp & cap & fp & top & W);exists base,sp,cap,fp,top;unfold Yj in W|-*.
rewrite(Field 8),(Field 16),(Field 232)by(cbn;tauto).
rewrite(Keys(strlit "scratch_ptr")), (Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W. }
set(builder:=BuilderKeyBuffer buf)in *.
assert(Both:Yee mid bs pl rows n bo arr tx log builder msg fence first /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Yez bs pl rows n bo arr tx log builder msg fence first mid)).
{ destruct Replay as[Replay|(Flag & Caller & Limit)].
2:{ pose proof(Pres(YR bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))as Tables.
split;[|intros NZ;exact(False_rect _(NZ Flag))].
split;[exact(Yu5 mid _ _ _ _ _ _ _ _ _ _ _ _ Tables Caller Limit)|split].
- exact(Yaye mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yaye mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
destruct(Replay(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ refine(YgRM mid child rec bs pl rows n bo arr tx log builder msg fence first
(Pres(YR bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))
Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
unfold Yab,Y8 in B|-*.
rewrite(Field 24),(Field 32),(Field 40)by(cbn;tauto).
rewrite Keys by(cbn;tauto);exact B.
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
unfold Ybf,Y8 in Links|-*;unfold Yj in Cells.
rewrite(Field 168),(Field 176)by(cbn;tauto);rewrite !Cells by auto;exact Links. }
exact(conj(proj1 Jm)(fun _=>Jm)). }
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
assert(Rec:forall i,i<=80 ->Yj mid rec i=Yj s rec i).
{ intros i I;unfold Yj;apply Keep.
- destruct Fc as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- apply(YJ6 child _ Fc);left;destruct Fc as(_ & Roof & _).
assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(Out:holds(suspended_output parent rec)(memory mid)).
{ refine(holds_local _ _ _ _ SO);intros a[(i & I & ->)|(i & I & ->)].
- apply Slot;cbn in I;lia.
- apply Rec;cbn in I;lia. }
assert(Pack:Ycn mid bs tx msg fence first[(parent,prev)] /\Ycp mid parent prev /\
Yjs mid bs tx msg fence first parent).
{ destruct Chain as(owns & R0 & Seg).
split.
- exists owns;split;[exact(Pres owns R0)|].
intros q u[Hit|[]]b len T;injection Hit as <- <-.
exact(Seg parent prev(or_introl eq_refl)b len(Ya8f s mid parent prev b len Full K T)).
- split;[exact(YmX s mid parent prev Full D Mono K)|].
intros l data cap Pub Data Cap Small Heap.
destruct Full as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:Yj s parent 88=panSem.Word l).
{ rewrite <-Pub;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj mid l i=Yj s l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B & X & T & O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
}
destruct Pack as(Cm & Pm & Lm).
destruct(YgBy mid bs pl rows n bo arr tx log builder msg fence first parent prev Fr Pm Cm Lm)as(Own & Floor).
split;[rewrite Rec by lia;exact L8|].
split;[apply(Yyu s mid parent prev);[intros i I;apply Slot;cbn in I;lia|exact Bank]|].
split;[exact(proj2 Both)|split;[|exact Paid]].
refine(conj(proj1 Both)(conj St(conj Ahead(conj Placed(conj Fr(conj Low(conj Gap(conj _(conj Out(conj Cm(conj Pm(conj Own Floor)))))))))))).
unfold Yab,Y8 in Buf|-*;unfold Yj in Slot.
rewrite(Slot 24),(Slot 32),(Slot 40)by lia;rewrite Keys by(cbn;tauto);exact Buf.
Qed.

Theorem Yi4G(before s t:S)bs pl rows n bo arr tx log buf msg fence first
child rec parent prev message rest result cut:
Yq9 before s child rec parent prev(n2w 2)message rest ->mapped s ->
Yf7q s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,s)=(Some result,t) ->cut<=clock t ->
spendable t parent<=spendable s parent+spendable s child.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Fr & Gap & A & C & Link)M Deposit Flow Run Time.
destruct(creation_cut s t child rec parent prev message result(proj1 M)Flow C A Link Run)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Resume).
destruct(Deposit sn mid Path Eq K Ch Msg Body
(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Path Run Body)))
as(Slot & Bank & Joint & Ready & Paid).
destruct(Resume Slot)as(u & last & Visit & Ev & Cur & Name & Kind & _ & Switch & Dispatch & End & _).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Visit).
pose proof Ready as(_ & (_ & _ & (empty & Empty) & _) & _).
pose proof(Yb6B mid u parent prev empty Switch Empty)as Eu.
set(Credit:=fun z:S=>spendable z parent<=spendable mid parent+spendable mid child).
assert(Frame:forall x y:S,(forall i,List.In i[32;64;192] ->Yj y parent i=Yj x parent i) ->
Credit x ->Credit y).
{ intros x y Same;unfold Credit,spendable,Ybh;rewrite !Same by(cbn;tauto);auto. }
refine(N.le_trans _ _ _ _ Paid).
change(Credit(Yl t));rewrite <-End;change(Credit last).
destruct(classic(Yj u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(Ygpv parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child _ Arm Ok.
exact(proj1(Yeyx mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev Yyw o
Ready ltac:(intros[H|H];discriminate H)Bank ltac:(change(mapped(Yl x));now rewrite Same)Child(eq_trans Same Switch)
(or_intror(or_intror eq_refl))Arm Ok)).
- refine(YdGN parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child Arm Ok.
exact(proj1(Yeyx mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev Yji o
Ready(fun _=>Joint ltac:(unfold Yj in Flag|-*;rewrite(f_equal memory Switch:memory u=memory mid)in Flag;exact Flag))Bank ltac:(change(mapped(Yl x));now rewrite Same)Child(eq_trans Same Switch)
(or_introl eq_refl)Arm Ok)).
Qed.
End QaFK.

Module Qc7n.
Import QbA.
Import QZ.
Import Qc5.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import extra.
Import QmL QacM QFK Qqk Qbg QHg QbL QgW.
Local Opaque guestAst.

Import QccD Qc7m Qcj QgW.

Import QdHq QcMu QaFK Qazm Q2r Q6i.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Theorem Yi6l(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:
YDX fin child rec parent prev ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Ybf fin child msg ->
lreach Qcz.finish_body fin site x ->YJ site(strlit "rollback_child_access")args ->
QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->G call ->
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
w2n rec<=w2n child ->YI3 fin bs tx msg ->
(forall sn mid,lreach Qcz.finish_body fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
memory x=memory mid ->Yj mid child 160<>panSem.Word(n2w 0) ->
YaBz fin mid child rec parent prev[]bs tx msg fence first /\YbFA fin mid bs tx msg child) ->
YeO dir(w2n arr+128) (w2n tx)owns call ->
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid /\YG kid /\
YeH call h kid ac sk /\Ybf call kid msg /\G z.

Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Below Reads Effect Covered.
refine(Yi6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
fin x child rec parent prev site args body ls rt r z Facts Cover Links At Here Enter Body End R Diff _ Covered).
intros sn mid Path Same Kid Run Mem.
destruct Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _ & _ & _ & Fr & _).
destruct(YbrE fin x site args At Here)as[Kind|(ds & _ & Eq & _ & _ & -> & _)].
2:{ exact(Ym7 fin mid child msg(eq_trans(eq_sym Mem)Eq)Links). }
pose proof(Ye2B fin x site args child Active At Here Kind)as Fail.
unfold Yj in Fail;rewrite Mem in Fail.
destruct(Effect sn mid Path Same Kid Run Mem Fail)as((Keep & _) & [Replay|(Zero & _)]).
2:{ contradiction. }
destruct(Replay Reads)as(_ & Cells).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,i=168 \/i=176 ->memory mid(child+n2w i)%w=memory fin(child+n2w i)%w).
{ intros i I;destruct Fr as(L & H & _).
apply Keep;[rewrite Yq by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in J;rewrite !Yq in Q by lia;lia. }
unfold Ybf,Y8 in Links|-*;unfold Yj in Cells.
rewrite(Field 168),(Field 176)by auto;rewrite !Cells by auto;exact Links.
Qed.
End Rollback.
End Qc7n.

Module QdHr.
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
Import Q8J Qjq.
Definition YbXc f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition Yeli(p:prog 64):bool:=match p with
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
YeM YaRh(YDL YbXc)h
|_=>base_leaf p end.
Example creation_checked:YeM Yeli(YDL YbXc)Yco=true.
Proof. vm_compute;reflexivity. Qed.

Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis store:forall de dv,YaoS(panLang.Store de dv)=true ->ProofBatch0063.Qis.YvX root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,YbXc f=true ->YJ site f args ->Yha root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qis.YvX root start P p) ->
YeM leaf(YDL YbXc)q=true ->ProofBatch0063.Qis.YvX root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Ms.
refine(YEG q s P leaf(YDL YbXc)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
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
Theorem Yjst:ProofBatch0063.Qis.YvX root start P Yco.
Proof.
refine(checked_finish_phrase Yeli _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\
tag=strlit "EvmErr" /\f=strlit "create_finish" /\YeM YaRh(YDL YbXc)h=true).
{ destruct p;try(left;exact Test).
destruct o as[[[a|] [[tag[key h]]|]]|];try(left;exact Test).
cbn[Yeli]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag & key & h & f & args & -> & Tg & -> & H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0078.Q8J.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YaRh h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YaoS]in S;try discriminate S;now apply store.
Qed.
End Effects.
End QdHr.

Module Qc7o.
Import Qac.
Import QdHr Qjq QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc5 QZe QMn Qcz QbF Qba5 QbK QaV Q8J QBT QQv QQ Ql5 QgR Qab Qao QJ QaW Qag QnF QsC QauK Qis QcU QN QOC Qln Qa3 QbU QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Definition YfKg(en:state 64 F)lower(watch:word 64):=
forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->
lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
G call ->memory call watch=memory en watch ->G z /\memory z watch=memory call watch.

Theorem YihT(en z sn mid:state 64 F)r lower watch:
mapped en ->Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n watch+8<=scratchStart ->Yag2 en bs tx msg fence first ->
YfKg en lower watch ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
evaluate(Yco,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x /\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->YatE x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx & Same).
split;[exact(Yb6i bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y /\Hold y /\Yx x=Yx y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y & My & ((Ry & W) & Same) & E & D & B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
refine(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcz.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaN _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qis.YvX Qcz.finish_body en P Yco).
{ refine(Yjst Qcz.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YP _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YamQ en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(Yqg _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[YaoS]in H;destruct(Yi5 de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YT4 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YalI _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(YBi _ _ _ _ _ _ _ Write).
rewrite(YafR x de k ev dst Off Ev Dst);cbn;split;[apply(Ypy ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YP _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:YM2 x f args \/step(set_locals ls(dec_clock x))y).
{ assert(Cases:Yy4 f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold YbXc in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold YM2;rewrite Local;exact(YamQ en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- right;intros(Rg & Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End(Time _ _ _ _ Inside Body)Rg Same)as(Gy & W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx
(Yb2g x y f args body ls rt o Mx(Yqg _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal(@Yx F)Same0)|exact(f_equal(@memaddrs 64 F)Same0)|exact(f_equal(@be 64 F)Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qc7o.

Module QcMv.
Import Qc7o QaaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qas Qh8 QdI Qc5 QbC QZe QMn Qcz QbF QbK QaV QQ Qab Qao QJ QaFq QbuP QbPN QMf QblT QsC QauK QcU Qaa QN Qaq Qa3 QG QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem YihP initial(ep en:state 64 F)lower base len watch:
mapped initial ->reached QG.entry_call initial YfB ep ->mapped ep ->
reached YfB ep Qcz.finish_body en ->
Ybd en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB ->
YD4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB ->
Yag2 en bs tx msg fence first ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YA base len watch ->
YaOs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->
YfKg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+ exact(Ydzk ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(Yf7o ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
YfB M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:Yabb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y(strlit "create_finish")args).
{
destruct(Ycvr en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YdLN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt(strlit "create_finish")args o y lower M0(Yn _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room
(Yqg _ _ _ _ _ At Empty)Enter Body End
(YaQc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfB body _ Inside All)Other R).
+ exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QcMv.

Module Qa1n.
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
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yb0J {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped a ->Yau a ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
forall p,YA b len p ->memory ep p=memory a p.
Proof.
intros M Links Bounds(_ & _ & _ & addr & lo & prior & Low & State & Floor & _)Epi b len L Size End p Cell.
destruct(Y7I a ep(proj1 M)Epi)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exact(f_equal(fun x=>memory x p)Eq).
- assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Yb8 a e Fe Links)as Le.
pose proof(YHZ a e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
destruct(YJ2 e last bs pl rows n bo arr tx log buf addr msg fence first floor
Me Le Bounds(YU7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live(fun t I=>N.le_trans _ _ _ Low(Floor t I))Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End Qa1n.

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
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO Qa1n QaGD QaS QbM Qa2 Qpa.
Section Frame.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (YeO dir lo(w2n tx)owns).

Lemma YLf(s t:state 64 F):
mapped s ->covered s ->
(forall h,Yo s h ->exists top,Yo t top /\w2n h<=w2n top) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len,owns b len ->lo<=w2n b ->w2n b+len<=w2n tx ->
forall a,YA b len a ->memory t a=memory s a) ->covered t.
Proof.
intros M Read Grow Dom Byte A I Keep.
pose proof Read as(h & parts & records & zones & ix & Ptr & Frozen & Span).
destruct(Grow h Ptr)as(top & End & G).
refine(covered_step dir lo(w2n tx)owns s t h top parts records zones ix Read Frozen M Ptr End G Dom Byte A I _).
intros b len P;destruct(Span b len P)as(O & L & H);exact(Keep b len O L H).
Qed.

Theorem YdoY(a ep:state 64 F)bs pl rows n bo arr log buf msg fence first frames floor:
mapped a ->Yau a ->YbH bs tx log bo arr floor ->
Yfm bs pl rows n bo arr tx log buf msg fence first a frames ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered a ->covered ep.
Proof.
intros M Links Bounds Storage Epi Sizes Read.
destruct(evaluate_invariants _ _ _ _ Epi)as(Dom & _ & Byte & _).
refine(YLf a ep M Read _ Dom Byte _ _ _).
- intros h H.
pose proof Storage as((ws & item & _ & _ & _ & hp & _ & _ & _ & Q & _ & Max & _) & _).
unfold Yo in Q,H;rewrite H in Q;injection Q as <-.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Bounds Links Storage Epi)as(_ & (_ & _ & _ & Lift) & _).
destruct(Lift(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;auto.
- refine(YbD _ _(Ybw _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- refine(YbD _ _(Ybw _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- intros b len O _ Hi;destruct(Sizes b len O)as(L & Size).
exact(Yb0J a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi b len L Size Hi).
Qed.
End Frame.
End QaJp.

Module QccE.
Import Qao.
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
Import QgD Qas Qep QdI QQO QuV QQ Qac QaOM Qabi Qi0 QN Qaq Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QmO QaJp QbM Qab Qaa Qa3 QQv Qcz Qjq Qabj QacM Qbg QHg.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (YeO dir lo(w2n tx)owns).

Lemma YbpQ(s x:state 64 F):
mapped s ->mapped x ->be x=be s ->memory x=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) ->
covered s ->covered x.
Proof.
intros M X Byte Mem Keys C.
refine(YLf dir tx lo owns s x M C _(eq_trans(proj2 X)(eq_sym(proj2 M)))Byte _ _ _).
- intros h H;exists h;split;[unfold Yo;rewrite Keys by discriminate;exact H|lia].
- apply Keys;discriminate.
- apply Keys;discriminate.
- now rewrite Mem.
Qed.

Definition YfJI(en:state 64 F):=
forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->covered mid.

Lemma YfIB(en x:state 64 F)site f args:
mapped en ->covered en ->YfJI en ->
f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->
lreach Qcz.finish_body en site x ->YJ site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->memory x=memory mid ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
refine(YbpQ mid x(YP _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run)).
rewrite Byte,(QHg.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
destruct K as[->| ->].
- destruct(YbrE en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(YbY5 en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(YbpQ en ds M X Byte Mem Keys C).
- destruct(YaHe en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
+ destruct(YaNT en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
exact(Step sn mid Lex E Ch Run Mem Keys).
+ exact(YbpQ en ds M X Byte Mem Keys C).
Qed.
End Switch.
End QccE.

Module Qa90.
Import QbM QdJ.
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
Import QbW QaO Qe0.

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Lemma Yb16 {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:
YFq s bs tx msg fence first hp old fresh warm owns ->
forall(t:state 64 F)stop,Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep.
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




Theorem Yfb1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent:
mapped s ->YFq s bs tx msg fence first hp old fresh warm owns ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yau s ->YeO dir(w2n arr+128) (w2n tx)owns s ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YaiM bs tx msg((old++fresh)++warm)parent fence a ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau t.
Proof.
intros M Layout(_ & Cat)Links(h & parts & records & zones & ix & Ptr & Frozen & Span)End Al Grow Keys Dom Byte Keep.
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep;left;left;left.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+ refine(Yb16 s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;apply Keep;left;left;now left.
+ refine(YbrU s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;apply Keep;right;pose proof(Span b len P)as(_ & _ & Hi).
unfold YA in C;lia.
- exact(Ya7e s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End Qa90.

Module Qc7p.
Import Qgf.
Import Qbp7 QdL QakC.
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
Import QbL QGm QabO Q9E QT QU QOv Qc5 Qm5 Qap Qf7 QaE Qabj Qm4 QaV QQd QQ QgR QxN Qd7 Q9B Qao QJ QsC QcU QeX QN Qa3 QbaU Q8r QKb QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcf Qbe0 QaRk.
Import extra.
Import SourceSemantics.

Import QaA QgD Qb9 Qas QbF QdX QlB QP7 Qh5 QaG Qaz QaO.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Lemma Yf8e(u z:state 64 F)child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->YG parent ->w2n child+280<=w2n parent ->
Ya u(strlit "child")child ->Ya en(strlit "child")child ->
YD u parent ->Ybd u ->Yee u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yb0O bs tx msg fence first u parent ->
YFq en bs tx msg fence first hp old fresh warm owns ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Yc0 u(Yh guestFn_incorporate_child_on_success)en ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,YaiM bs tx msg((old++fresh)++warm)parent fence watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous & rest & Pl & Cur & Pk & C & Logs)Rows Cover Visit Run.
assert(Stack:Ya0 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yd0 u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YUE u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(Yqk en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
_ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold Yf5;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(Yad8 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own & Floor).
destruct(Y4Y u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L)as(Log & Union).
set(R:=YaiM bs tx msg((old++fresh)++warm)parent fence).
assert(Entry:Yiy en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(YbRa u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(YbvM u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Early].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Ypy;[exact Fr|cbn in J;intuition lia|lia]|
apply Ypy;[exact Fr|lia|lia]]. }

exact(YdbL u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch'
Ptr Limit Band(or_introl(or_intror eq_refl))Away Entry Union Run).
Qed.

End Body.
Import Qbrl QbSO Qb2Y Qbb4 Q9S QcU QaG Qar Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa3 QU Qc5 QY Qap Qae QaL Qad QT.
Open Scope N_scope.
Import Qbb4 QaxV QbP Qkr QaE Qm5 Qah Q5U.
Import Qb9F QbaU QP2 QKb QZ Qax Q9T.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yccb).
Local Example YaFT:arena_check YcCY success=true /\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YcWV=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qbp7 Qa90 QmO Qaa Qae QaaV Qya QmL QbK Qgf QakC Qh5.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma YjNY(en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:
YDX en child rec parent prev ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau call ->
YeO dir(w2n arr+128) (w2n tx)owns call ->
forall ev,YD x ev ->
(YG ev ->Yb0O bs tx msg fence first x ev) ->
YdLL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybd x)by exact(Yqg _ _ _ _ _(Yac _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child /\YD x parent /\site=Yc0).
{ destruct(YaHe en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(YaNT en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YRP en ds P);exact Ev.
- split;[unfold Ya;rewrite(YRP en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold YD in Actual,Active;rewrite Actual in Active;injection Active as <-.
destruct Here as(_ & <-).
destruct(YcG x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(YCH _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yee x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 call x bs tx msg fence first eq_refl _
(Yd4 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yu5 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yb8 call x eq_refl(proj2 R))KeyGap).
- split.
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(YFq call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached Yc0 x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Y9X success call z hp _(proj1 YaFT)Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(Yf8e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)L Cover Visit Body)as Keep.
split.
2:{ intros a LowA;apply Keep;right;pose proof L as(_ & _ & _ & _ & F & _);lia. }
refine(Yfb1 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L(proj1 R) (proj2 R)Reads Stop Align Grow _ Dom Byte Keep).
- intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YaFT)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qah.Yao key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End Qc7p.

Module QbZl.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.



Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.

Definition YetK(en:state 64 HostMemory.HostMemory)lower :=
forall site f args x body ls rt r z,
(f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->
lreach Qcz.finish_body en site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->G call ->
forall ev,YD x ev ->
if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid /\YHl(memory call)kid 168 264 /\YHl(memory call)kid 176 272) ->
YeRg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z
else ~Yajv call ev ->YdLL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.



End Driver.
End QbZl.

Module QcMw.
Import Qa1 Qeg QdN QiD.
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
Import QaA QgD QcH QalQ Qf3 Qb9 Qpa QaRe Qas QdI QQO Qv2 Qbj Qaj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab QJ Qac QgK Qabi QiS Qje QbZj Qi0 QbUb QqQ QN QG Qad QcC.
Import Qep QaPc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa8l Qcj Qap QjU QnF QuO QaE QY Qw2 QcU QcO.

Lemma YeyQ {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:
mapped x ->YbH bs tx log bo arr floor ->Yau x ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(Qep.epilogue_call,x)=(None,ep) ->
YG child ->Ybf x child msg ->Ybf ep child msg.
Proof.
intros M Bounds Links H Run Fc Link.
destruct(Y7I x ep(proj1 M)Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ exact(Ym7 x ep child msg(f_equal memory Eq)Link). }
destruct H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Y6v x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Fe Links)Bounds Live W)as(_ & _ & High & _ & Groups).
apply(Ym7 last ep child msg(f_equal memory Fl)).
exact(Ycqi e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
Live High Groups Fc(Ym7 x e child msg(f_equal memory Fe)Link)).
Qed.

Lemma Yi42 {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child
(Live:state 64 F->Prop)lower:
mapped head ->reached driver head Ybv a ->
YbH bs tx log bo arr floor ->Yau a ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,Ydx Live head u lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first u frames) ->
Ydx Live head a lower ->(forall x,Yl x=Yl a ->Live x) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->Yl en=Yl ep ->
YjD a ep ->YD en child ->Ybf en child msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(_ & _ & _ & _ & Warm & _).
destruct Warm as(ev & rec & aa & ak & Fc & _ & _ & (Ev & _) & _ & _ & L).
unfold YD in Act,Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
exact(Ym7 ep en ev msg(f_equal memory Eq)
(YeyQ a ep bs pl rows n bo arr tx log buf msg fence first frames floor ev(path_mapped _ _ _ _ M Site)
Geo Links Data Epi Fc L)).
Qed.
End QcMw.

Module QuQ.
Import Qoc QaW.
Import Qcx.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import QbZl QLA Qhq Qw2 Qbj QbE.
Lemma actual_child_path {F}(mid ep:state 64 F):
Ya mid(strlit "done")(n2w 1) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv mid YfB ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybv mid YG5 mid).
{ change(reached(If Yy9 YG5 panLang.Skip)mid YG5 mid).
eapply reached_child;[apply reached_root|exact(branch_run Yy9 YG5 panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybv mid(Seq Qep.epilogue_call YXe)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybv mid YXe ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run Yky YoH YfB ep(n2w 0)Kind).
Qed.
Section Driver.

Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.


Let L:=fun s=>G s /\Yce s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower :=
forall pre,live_history L s pre ->Yal Yap pre=true ->lower+1<=clock pre ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
YjD pre en ->mapped en ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->
forall child rec parent prev,YDX en child rec parent prev ->
Yj en parent 216=panSem.Word(n2w 0) ->
YetK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.



End Driver.
End QuQ.

Module Qxz.
Import Q44 QOR Qpa Qa1b.
Import QccE QaJp.
Import Qc7p Qaz.
Import Qc7n QaFK Qazm Q6i Qjq.
Import Qic.
Import Qcf.
Import Qoc QaW.
Import Qcx.
Import QdA QbE Qbj Qag.
Import Qd6 Qao Qbr QgR Q6E Qd7.
Import QZe QMn QBT QQv Qa3 Q6u Qbl3 Qbl1 Q7a Q63 Qbl2 QAo QOv.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import Qw2 QbHI Qya QYc Q1S QwM QP1 Qba5 Qld QuU Qdd Qai Qae Qaj QdX.
Local Opaque guestAst.

Import QbZl QLA Qhq Qw2 Qbj QbE.

Import QcMw QuQ QaaV Qlc Qcj.
Import QlB Qb39 Qazm QaON QbJC.
Lemma Yi44 {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot
(Live:state 64 F->Prop)lower:
mapped head ->reached driver head Ybv a ->
YbH bs tx log bo arr floor ->Yau a ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall u,Ydx Live head u lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first u frames) ->
Ydx Live head a lower ->(forall x,Yl x=Yl a ->Live x) ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->Yl en=Yl ep ->
YjD a ep ->YD en child ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord slot) ->
w2n slot<=w2n child /\YI3 en bs tx msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act Cur.
destruct(Stored a Origin)as(frames & Data).
destruct Origin as(x & Past & On & Cut & Same & Hist).
destruct(Heads x Hist On Cut)as(_ & _ & _ & J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(Runtime & _ & _ & _ & Warm & Core & _).
pose proof(head_reads a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(conj(Yiw a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Core)Warm))as Read.
split.
2:{ refine(Ydjg ep en bs tx msg Eq _).
exact(proj1(Yf7v a ep bs pl rows n bo arr tx log buf msg fence first frames floor
(path_mapped _ _ _ _ M Site)Geo Links Data Epi Read)). }
destruct Warm as(ev & rec & aa & ak & Fc & _ & Gap & (Ev & Cont & _) & _ & _ & L).
unfold YD in Act,Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as <-.
change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord slot))in Cur;rewrite Eq in Cur.
change(FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord slot))in Cur.
rewrite(proj1(proj2 High))in Cur by(cbn;tauto);rewrite Cont in Cur;injection Cur as <-;lia.
Qed.
Section Driver.


Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.


Let L:=fun s=>G s /\Yce s.

 
Definition YgSL(en:state 64 HostMemory.HostMemory) (lower:N) :=
forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->lower+1<=clock mid ->
YeO dir(w2n arr+128) (w2n tx)owns mid.

Definition YgFR(start s ep:state 64 HostMemory.HostMemory)lower :=
forall pre,live_history L s pre ->Yal Yap pre=true ->lower+1<=clock pre ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L pre ->
forall en r z,reached YfB ep Qcz.finish_body en ->
child_run YGZ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->Yl en=Yl ep ->
YjD pre en ->mapped en ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->G en ->
forall child rec parent prev,YDX en child rec parent prev ->
Yj en parent 216=panSem.Word(n2w 0) ->
Ybf en child msg ->
YeO dir(w2n arr+128) (w2n tx)owns en ->
(exists stop,bytes=w2n stop-w2n packet /\Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower) ->
YgSL en lower.


Lemma YaYk start head a b ep lower stop sel:
YeO dir(w2n arr+128) (w2n tx)owns a ->
w2n(YE bs)+59<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
bytes=w2n stop-w2n packet ->
mapped head ->reached driver head Ybv a ->
YbH bs tx log bo arr floor ->
(forall x,live_history L head x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall u,Ydx L head u lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first u frames) ->
Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower+1<=clock b ->
Ydx L head a lower ->L a ->evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->evaluate(YfB,ep)=(None,b) ->G ep ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel ->
(forall en z result child rec parent prev,
Yl en=Yl ep ->reached driver head Qcz.finish_body en ->mapped en ->Yau en ->
evaluate(Qcz.finish_body,en)=(result,z) ->lower<=clock z ->YDX en child rec parent prev ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
evaluate(Yco,sn)=(None,mid) ->lower<=clock mid ->
YaBz en mid child rec parent prev[]bs tx msg fence first /\YbFA en mid bs tx msg child) ->
YgFR start head ep lower ->
finish_rows_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros AtReads KeyGap Cover Len M At Geo Heads Stored Done E Cut Origin Live Epi Kind Arm Ge Body Event Provide
pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero.
destruct(Stored a Origin)as(frames & Data);
pose proof(path_mapped _ _ _ _ M At)as Ma;
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo(proj2(proj1 Live))Data Epi)as(_ & Protected & _).
assert(Stable:forall x,Yl x=Yl a ->L x).
{ intros x Same;destruct Live as((R & Links) & ev & slot & Fr & Small & Gap & Stack).
split;[split;[exact(YfV a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Yb8 a x Same Links)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya0(Yl x)ev slot);rewrite Same;exact Stack.
}
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & Cur & _).
pose proof(Yi42 start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child L lower
M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act)as Kid.
destruct(Yi44 start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child rec L lower
M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act Cur)as(Rec & Read).
assert(ReadsEn:YeO dir(w2n arr+128) (w2n tx)owns en).
{ apply(Ym8 _ _ _ _ ep en Entry).
refine(YdoY dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2(proj1 Live))Geo Data Epi _ AtReads).
destruct(proj1(proj1(proj1 Live)))as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low & Size & _);auto. }
assert(Packed:Yanm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
pose proof(YaP9 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(YadN bs tx msg fence first x Keys)Epi Kind Entry Protected)as Frames.

unfold L,G in Live,Ge,Gn,H;rewrite Len in Live,Ge,Gn,H.
exact(proj1(Body a b At Done E ltac:(lia)
(ex_intro _ x(conj Past(conj Enabled(conj Tick(conj Same H)))))Live ep Epi Kind
(actual_child_path a ep Done Epi Kind)Arm Ge en r z Here Edge Entry Run Flow ltac:(lia)Gn Frames)).
}
enough(Prep:YgSL en lower).
{ assert(Advance:forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Yco,sn)=(None,mid) ->
YeO dir(w2n arr+128) (w2n tx)owns mid /\
(Yj mid child 160<>panSem.Word(n2w 0) ->
YaBz en mid child rec parent prev[]bs tx msg fence first /\YbFA en mid bs tx msg child)).
{ intros sn mid Lex E0 Ch R0.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[v|]eqn:K.
- exact(Yc9S sn mid v K ltac:(congruence)R0).
- rewrite(proj1 creation_shape),evaluate_eqn in R0;cbn[evaluate_body eval]in R0;rewrite K in R0;discriminate. }
subst mid;split;[exact(Ym8 _ _ _ _ en sn E0 ReadsEn)|].
intro Nonzero;split;[|left;exact(Yx8 en sn bs tx msg E0)].
split;[intros a0 _ _;exact(f_equal(fun z0=>memory z0 a0)E0)|].
split;[intros key _;exact(f_equal(fun z0=>FLOOKUP(globals z0)key)E0)|].
split.
- intros O X;exists O;split;[exact(YgR en sn _ _ _ _ _ _ E0 X)|auto].
- intros p0 q0 _ b0 len _ addr _;exact(f_equal(fun z0=>memory z0 addr)E0). }
pose proof(YaN _ _ _ _(Yac _ _ _ _ Lex))as Tm.
rewrite Run,R0 in Tm;cbn[snd]in Tm.
split;[exact(Prep sn mid Lex E0 K Ch R0 ltac:(lia))|].
intro Nonzero.
exact(Event en z r child rec parent prev Entry(Yn _ _ _ _ _ _ At
(Yn _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here))Men(proj2 Gn)
Run ltac:(lia)Facts sn mid Lex E0 K R0 ltac:(lia)). }
assert(Switch:YfJI dir tx(w2n arr+128)owns en)
by(intros sn mid Lex E0 Ch R0;exact(proj1(Advance sn mid Lex E0 Ch R0))).
intros site f args x body ls rt o last[->| ->]Lex Named Enter call Eval End Cost Reg ev Ev.
- assert(B:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite B;intro Diff.

refine(Yi6l bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x child rec parent prev site args body ls rt o last Facts Cover Kid Lex Named Enter Eval End Reg Diff Rec Read _ _).
+ intros sn mid Path E0 Ch R0 _;exact(proj2(Advance sn mid Path E0 Ch R0)).
+ exact(Ym8 _ _ _ _ x call eq_refl(YfIB dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_introl eq_refl)Lex Named)).
- assert(B:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
rewrite B;intro Nonempty.
pose proof(Ym8 _ _ _ _ x call eq_refl(YfIB dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_intror eq_refl)Lex Named))as ReadCover.
refine(YjNY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
en x last child rec parent prev site args body ls rt o Facts Cover KeyGap Lex Named Enter Eval End Reg ReadCover ev Ev _).
intro Placed;unfold G in Reg;rewrite Len in Reg.
exact(Packed site args x body ls rt o last Lex Named Enter Eval End Cost Reg ev Ev Placed Nonempty). }
refine(Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn(ex_intro _ stop(conj Len Packed))).
Qed.
End Driver.
End Qxz.

Module Qaoi.
Import Qad.

Import QiS Qc7n Qlc.
Import Qc7o QcMv QaaV Qxz QaJp QaeU QccE QjU Qpa Qjq QaS QbM Qa2.
Import SourceSemantics.
Import Qa5.
Import QdA QbE Qbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgD Qas Qh8 Qep QU QdI QbC Qcz QiR QuV Qa1 QaV QQ QaQ Qab QcO QJ Qac Qb4W QaGD QaIY QaXc Qa0q QmO QnF QsC Qi0 Qec QcU Qic QN Qaq QcC.
Import QtU QbPN QauK QbK QbF Qaa.
Import QbZk QaFq Qbl8 QMf Qano QPb QaPc QG QaE.
Import Qb4X Qao Qa3.
Import Qaz Qbp7 QOv Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem creation_covered start s lower(sel:word 64->N->Prop):
mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybv a ->Ybt a log ->
YD4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybv) ->
(forall base len,sel base len ->88<=w2n base /\24<=len) ->(forall base len,sel base len ->owns base len) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YbH bs tx log bo arr floor ->
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) ->
forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->lower+1<=clock b ->Ydx L s a lower ->
L a ->YeO dir(w2n arr+128) (w2n tx)sel a ->
forall ep,evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv a YfB ep ->
evaluate(YfB,ep)=(None,b) ->G ep ->
YgFR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin(Ga & Sa)Read ep Epi Kind Path Arm Ge
pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet
sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames & Head).
pose proof(Y21 _ _ _ _ _ Read)as Keep.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)
as(Links & Protected & Move).
assert(Frames:Yag2 en bs tx msg fence first).
{ destruct Origin as(x & Past & Enabled & Tick & Same & H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank & Keys).
exact(YaP9 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank
(YadN bs tx msg fence first x Keys)Epi Kind Entry Protected). }
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybd a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
assert(Cov:YeO dir(w2n arr+128) (w2n tx)sel en).
{ apply(Ym8 _ _ _ _ ep en Entry).
exact(YdoY dir tx(w2n arr+128)sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma
(proj2 Ga)Bounds Head Epi Sizes Read). }
enough(C:YeO dir(w2n arr+128) (w2n tx)sel mid).
{ destruct C as(h0 & ps & rs & zs & ix & Ptr & Fr & RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick & RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(YaAM en sn mid Men E0 R0)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_ & _ & Byte & _).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite E0).
refine(YLf dir tx(w2n arr+128)sel en mid Men Cov _ Dom
(eq_trans Byte(f_equal be E0))_ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp & _ & _ & _ & Ptr & _ & Max & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Stop & Gt & _).
exists top;auto.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(YbD _ _(Ybw _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- rewrite <-(f_equal globals E0:globals sn=globals en).
refine(YbD _ _(Ybw _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max;unfold YA in Cell;lia. }
refine(YihT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p
Men(Yqg _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames _
Run Flow ltac:(lia)Gn Lex E0 R0).
assert(Restore:YaOv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfB).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Ybsw bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev & slot & Fr & _ & _ & Act & _).
assert(Ae:YD ep ev).
{ unfold YD;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Ybsy bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(YP _ _ _ _ Epi Ma)Bounds Seed0
(YaaV ep site call eq_refl(@Ybo7 HostMemory.HostMemory ep ev q site args(YP _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(YaQc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybv YfB ep Path(Publish a At Names))as All.
refine(YihP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YP _ _ _ _ Epi Ma)HereEn(Yqg _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames(proj1(Sizes base len Pick))
(proj2(Sizes base len Pick))High Cell _).
exact(proj2(Body a b At Done E ltac:(lia)Origin(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow ltac:(lia)Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qaoi.

Module QaUL.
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
Import QaA QgD QaFi QaHy Qab5 Qae7 Q2r QafQ QafR Q45 Q6g Qb9 Qpa Qas QY QT QU QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj Qj8 QQ Qbq QJ Qac Qag QaFK Q6i QaHE QaON Qabi Q4w QaPu QaP5 QeX Qi8 QN Qbh QgS QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YdzB(x y:T)bs pl rows n bo arr tx log buf msg fence first floor address:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(exists e last,Yl e=Yl x /\witer journal_guard journal_body e last /\Yl y=Yl last) ->
Yqj x y bs tx msg /\YjD x y /\Yb1 x y bs tx msg fence first.
Proof.
intros M Links Bounds Live(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
pose proof(Yb8 x e Xe Links)as L.
split.
- exact(YyU x e y bs tx msg(Yx8 x e bs tx msg Xe)
(YyU e last y bs tx msg
(Yf8j e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W)
(Yx8 last y bs tx msg Ye))).
- destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me L Bounds Le W)as(_ & _ & High & Move & _).
split;[exact(Yn3 x e y(Ymc x e Xe)(Yn3 e last y High(Ymc last y Ye)))|].
intros O U.
exact(Ya1 last y _ _ _ _ _ Ye O(Move O(Ya1 x e _ _ _ _ _ Xe O U))).
Qed.

Lemma YeZQ(x y:T)child:
YG child ->YjD x y ->spendable y child=spendable x child.
Proof.
intros(L & Roof & _) (High & _).
change(w2n child+280<=2965299200)in Roof.
change(forall a,scratchStart<=w2n a ->memory y a=memory x a)in High.
unfold spendable,Ybh,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.

Lemma Yi49(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:
YG child ->mapped x ->scratchStart<=w2n rec ->Yau x ->
YbH bs tx log bo arr floor ->
Ycn x bs tx msg fence first((parent,prev)::rest) ->
YPB x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Yco,sn)=(None,y) ->
YaBz x y child rec parent prev rest bs tx msg fence first /\
Yqj x y bs tx msg /\spendable y child<=spendable x child.
Proof.
intros Fr M Low Links Bounds Chain Park Eq K C NZ Run.
split;[exact(Yf7w x sn y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Low Links Bounds Chain Park Eq K C NZ Run)|].
destruct Park as((address & Live) & _).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YaNQ sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(YdzB x y bs pl rows n bo arr tx log buf msg fence first floor address M Links Bounds Live
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as(Replay & High & _).
split;[exact Replay|rewrite(YeZQ x y child Fr High);reflexivity].
Qed.

Theorem Yi4C(s en z h last t:T)child(rec parent prev:word 64)rest tail err empty bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
scratchStart<=w2n rec ->Ycn s bs tx msg fence first((parent,prev)::rest) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
YPB s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->
YaK s child rec tail ->Yi9 child rec tail ->
YaBz s t child rec parent prev rest bs tx msg fence first /\
Yqj s t bs tx msg /\spendable t child<=spendable s child.
Proof.
intros M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park Chain Geo.
split;[exact(Yf7n s en z h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park)|].
destruct Reserve as(owns & Rt & Seg);destruct Park as((address & Live) & Sep).
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(Yahl s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).

destruct(Ybxi s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
destruct(YdzB h u bs pl rows n bo arr tx log buf msg fence first floor address
Mh(Lh Links)Bounds L(Yarn h u Mh Restore))as(Replay & High & Move).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }

split.
{ set(builder:=BuilderKeyBuffer buf)in *.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & Tables & _).
destruct(YeYf s h bs pl rows n bo arr tx log builder msg fence first child Fr Fee Tables)
as(Pass & _ & FirstReplay).
set(O:=YR bs pl rows n bo arr tx log builder fence first).
destruct(YeYf u t bs pl rows n bo arr tx log builder msg fence first child Fr Change
(Move O(Pass O Tables)))as(_ & _ & FinalReplay).
exact(YyU s h t bs tx msg FirstReplay(YyU h u t bs tx msg Replay FinalReplay)). }
pose proof(YeX9 u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
pose proof(YeZQ h u child Fr High)as U.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Pre;exact M).
assert(Eq:Yx en=Yx s)by(change(Yx(Yl en)=Yx(Yl s));now rewrite Pre).
pose proof(proj1(YrG s en child rec tail Eq Chain))as Ce.
pose proof(YeVt en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yl t)child<=spendable(Yl s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yl h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.

Theorem YiqR(s:T)bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message tail empty cut:
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
scratchStart<=w2n rec ->w2n child+280<=w2n parent ->YG parent ->
Ycn s bs tx msg fence first[(parent,prev)] ->
YPB s[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->
YaK s child rec tail ->Yi9 child rec tail ->
(forall sn mid,reached Qcz.finish_body s Yco sn ->
Yl sn=Yl s ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit s s mid child message ->
YaBz s mid child rec parent prev[]bs tx msg fence first /\
YbFA s mid bs tx msg child /\spendable mid child<=spendable s child) ->
YcTh s bs tx msg fence first child rec parent prev message cut.
Proof.
intros M Fr Act Empty Links Bounds Low Above Fp Reserve Park Chain Geo Normal sn mid Path Eq K Ch Msg Run Time.
enough(Step:YaBz s mid child rec parent prev[]bs tx msg fence first /\
YbFA s mid bs tx msg child /\spendable mid child<=spendable s child).
{ destruct Step as(Frame & Replay & Pay);refine(conj Frame(conj Replay _)).
apply N.add_le_mono;[|exact Pay].
assert(Keep:forall i,i<=192 ->Yj mid parent i=Yj s parent i).
{ intros i I;apply(proj1 Frame).
all:destruct Fp as(_ & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- destruct Geo as(_ & Gap & _);rewrite Yq by lia;lia.
- apply(YJ6 child _ Fr);right;rewrite Yq by lia;lia. }
unfold spendable,Ybh;rewrite !Keep by lia;reflexivity. }
destruct(classic(Yj s child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ destruct(Yi49 s sn mid child rec parent prev[]bs pl rows n bo arr tx log buf msg fence first floor
Fr M Low Links Bounds Reserve Park Eq K Ch Fail Run)as(F & Re & P);exact(conj F(conj(or_introl Re)P)). }
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory s)).
destruct(YaqP _ _ _ _ _ _ Path(proj1 M)K Ch Msg Z Run)
as(d & done & Site & C & N & Same & [(rv & Body & End)|(err & h & last & Body & _ & Err & H & Handler & End)]).
- apply(Normal sn mid Path Eq K Ch Msg Run Time);split;[exact Zero|].
exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Body End))))).
- destruct(Yi4C s d done h last mid child rec parent prev[]tail err empty bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Empty Links Bounds Low Reserve(eq_trans Same Eq)Body H Err Handler End Park Chain Geo)as(F & Re & P);exact(conj F(conj(or_introl Re)P)).
Qed.
End QaUL.

Module Qbsf.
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
Import QaA Qkh QaTP Qae7 QaG2 QakH Qb9 Qpa Q8N QTz QdA Qas QY QT QU QdI Qjq Qcz QZ Qap QaE QQ QJ Qac Qag QaFK QaUL Qacw Q6i QMf QauK QAv Q4w QeX QjA QaG QmP QN Qaq Qbh QgS Qnt Qad Qbo QcC Qae.
Import Qaz Qadd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition Ydzy(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qcz.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) ->mapped x ->YD x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
Yb1 en x bs tx msg fence first ->Yau x ->YWk bs tx msg fence first x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->
(forall a,w2n rec<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
Yau y /\w2n(YE bs)+59<=w2n tx /\YeG x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,Yef en p b len ->
forall a,YA b len a ->memory y a=memory x a).

Lemma Yi6i(en mid:T)child(rec parent prev:word 64)rest message bs pl rows n bo arr tx log builder msg fence first:
w2n rec<=w2n child ->Yak en bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->mapped en ->YD en child ->YG child ->
Ycn en bs tx msg fence first((parent,prev)::rest) ->Yau en ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\YiV en bs tx msg fence first target) ->
Ydzy en mid child rec message bs tx msg fence first((parent,prev)::rest) ->
YaBz en mid child rec parent prev rest bs tx msg fence first /\
YbFA en mid bs tx msg child /\spendable mid child<=spendable en child.
Proof.
intros Ord Tables Low M A Fr(owns & R & Seg)Links Ret(target & Read & Above0 & Held)Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(YdSR en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

destruct(YaWg en x bs pl rows n bo arr tx log builder msg fence first _ _ Step Tables)
as(Pass & _).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YWk bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(YbLW en bs tx msg fence first key Held)as(wide & T & Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))
(proj2 Safe(strlit "frame_mem_ptr")ltac:(cbn;tauto))
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)Zero Code Len Addr Cell Msg Small Bound Pass
(YsY en x bs tx msg fence first owns _ _ R Step Links)Tgt Body MG D B)
as(Wy & Ky & Caller & Limit & Reg & Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
2:{ split.
- right;split.
+ unfold Yj;rewrite Mem,Wy;[exact Zero|].
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
+ exact(conj(YGe y mid MG D B Caller)Limit).
- refine(N.le_trans _ _ _ _ Debit).
assert(Keep:forall i,i<=192 ->Yj mid child i=Yj x child i).
{ intros i I;unfold Yj;rewrite Mem;apply Wy.
destruct Fr as(_ & Roof & _);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
unfold spendable,Ybh;rewrite !Keep by lia;reflexivity. }
split;[intros q Above Off;rewrite Mem,(Wy q Above);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(Yiz y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
Qed.

Lemma YenQ(start x en:T)bs pl rows n bo arr tx log buf msg fence first floor
child rec parent prev message rest cut:
mapped en ->YbL start x ->YjD x en ->
Yq9 x en child rec parent prev(n2w 2)message rest ->
Yau en ->YbH bs tx log bo arr floor ->
Ydzv bs pl rows n bo arr tx log buf msg fence first en ->
YPB en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->
Yag2 en bs tx msg fence first ->
(forall sn mid,reached Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->cut<=clock mid ->
returned_deposit en en mid child message ->
Ydzy en mid child rec message bs tx msg fence first[(parent,prev)]) ->
YcTh en bs tx msg fence first child rec parent prev message cut.
Proof.
intros Me Bank High(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & Room & A & R & Link)Links Geo
(Joint & ev & r & p & pr & k & m & Stack & Lk & Above & _ & _ & _ & _ & _ & _ & Reserve & _)Park Frames Create.
destruct(YaVa start x en child rec _ Bank Chain Low High)as(Ce & Sep).
pose proof Stack as(Ev0 & Cur0 & (empty & Empty) & _);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Lk as(P0 & P8 & _).
pose proof Link as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
refine(YiqR en bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message
_ empty cut Me Fc(proj1 Ce)Empty Links Geo Low Above Fr Reserve Park Ce Sep _).
intros sn mid Path Eq K Ch Msg Run Time Ret.
refine(Yi6i en mid child rec parent prev[]message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ltac:(lia) (proj1(proj1(proj1 Joint)))Low Me(proj1 Ce)Fc Reserve Links Ret _(Create sn mid Path Eq K Ch Msg Run Time Ret)).
pose proof(proj1 Ret)as Zero.
destruct Frames as(kid & slot & par & Active & Current & _ & _ & _ & kind & pm & Tag & Msg0 & Target).
unfold YD in Active;rewrite(proj1 Ce)in Active;injection Active as <-.
rewrite(proj1(proj2 Ce))in Current;injection Current as <-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as <-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as <-.
exact(Target eq_refl Zero).
Qed.
End Qbsf.

Module Q5v.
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
Import QaA QgD Qpa QTz Qas QY Qh8 Qep QU QdI Qjq Qcz QiR QcW Qa1 Qbj Qcc QaV Qa5 QQ QaQ Qab QcO QJ Qac QaGD QaaV QmO QaHE QnF QsC QauK QjU QiS QaTZ Qje Qi0 QcU Qaa QN Qaq QcC.
Import QaR6 QaNC QG Qan QbC.
Import QaaF.
Import Q6i Q4w QeX QjA Qap.
Import QMf Q2r QaW Qb9 QaR Qae Qbo QaE QT.
Import QaFV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Yjp(en:state 64 HostMemory.HostMemory)lower(GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=
forall u v hp len rv,reached Qcz.finish_body en(Yh guestFn_set_code)u ->
YWk bs tx msg fence first u ->
Ya u(strlit "code")hp ->Ya u(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
G u ->GoalAt u v.

Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=
Yb1 u v bs tx msg fence first /\
forall more,YZ u bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->YA b l watch ->
memory v watch=memory u watch.

Definition YpY(u v:state 64 HostMemory.HostMemory):=
forall w,scratchStart<=w2n w ->YZw u w ->YbfS u v /\memory v w=memory u w.

Lemma history_finish_from_creation start s lower sel:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->
w2n YF<=w2n bs ->w2n YF<=floor ->w2n YF<=w2n arr+128 ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbH bs tx log bo arr floor ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
YgT start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yal Yap x=true ->lower+1<=clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,Ydx L s a lower ->exists frames,Yfm bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qcz.finish_body en ->Ybt en log ->
forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->
YA base len p ->
YV1 Qcz.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qcz.finish_body en ->Ybt en log ->
Yjp en lower history_setter_heap) ->
(forall en,reached driver s Qcz.finish_body en ->Ybt en log ->
Yjp en lower YpY) ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YcTe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _ Path Here))
Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcz.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))
Sponge Floor Arr _ _ _ _).
- destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size[Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:Ydx L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames & Head).
assert(Names:Ybt a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qcz.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma Hit)_ Geo
(YlK Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
ltac:(split;reflexivity)Room base len(Sub _ _(Incl base len Sel))Low Cell _).
+ intros q size[Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+ intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At Hit)
(YlK Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
base len p Sel Low Top Cell more(fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp & os & fs & ws0 & _ & _ & _ & _ & Tx & Fence & _).
destruct Cell;lia. }
destruct Origin as(x & Pr & On & Low & Same & Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank & _) & Packet & _).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite <-Same;exact Ma).
pose proof(Yb8 a x(eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:YjD x en).
{ destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(A & C & _).
pose proof(Storage x Hist On ltac:(lia)ev rec tail(conj A(conj C Spill)))as Head.
destruct(Y7T a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (YiB _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_ & Protected & _).
exact(Yn3 x a en(Ymc x a Same)
(Yn3 a ep en Protected(Ymc ep en Entry))). }
destruct(YWR start x ep en Bank Kind Entry High)
as(child & rec & parent & prev & kind & pm & rest & Chain & _).
pose proof(Storage x Hist On ltac:(lia)child rec _ Chain)as Head.
refine(YcTB start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry
(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(YgJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaN _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:Ybt a log).
{ pose proof(YiB _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
destruct(Heap en(Yn _ _ _ _ _ _ At Hit)
(YlK Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move & Keep).
pose proof(Cells en(Yn _ _ _ _ _ _ At Hit)
(YlK Ybv a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)
u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->YZw u w).
{ intros w Bound.
destruct Bank as(ev & slot & tail & root & stack & Ex & _).
destruct(proj1 Ex)as(_ & _ & _ & base & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & S0 & F0 & _ & Ord & _).
destruct Cursor as(sp & Ptr & Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as <-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O & R & Seg).
destruct(Seg p q I base size Rel)as(Held & Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_ & _ & _ & Tx & _).
destruct R as(h & os & fs & ws0 & _ & _ & _ & _ & TF & FM & _);lia.
Qed.
End Driver.
End Q5v.

Module Qy4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcH Qho QaIu QY QaK Qdi Qa1 Qca Qak Qc6 Qab QaH QcO Qor Qac QV4 Qo7 Qacv Qar Qay Qad.
Import Qan Qbj QaD QbE Qa5 QQ QaQ Qcy Qai QJ Qb4U Qul Qb4V QaWj Qp8 QiS Qje Qvw QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QvV Q2T Qxc.

 
Theorem YcTQ input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjL head lower Live ->Yblo head(lower+1+1)Live ->
YcsO start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
live_history Live head x ->YqW start bs pl rows n bo arr tx log buf msg fence first x) ->
forall last,live_history Live head last ->lower<clock last ->Y3w head(clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(YbqR Live head last Past x Pr ltac:(unfold cut in *;lia)). }
refine(YcS5 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- clear Past;intros x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(Yey4 Live head x y Past On Run Next Hy)as(Lx & Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yl y<>Yl x).
{ intro E;revert Change;unfold Y5l,Yj.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? & _ & N)];exact(N eq_refl). }
pose proof(Ready x Past On ltac:(lia))as Hist.
destruct(Writers x y j Past On Run Next ltac:(lia)W Lx Hist Ly Old Diff)as(End & Call).
split;[intro C;exact(proj2(End C)hp ws item next Hp X Y)|].
intros pc u op a NC Pc Visit Fetch Exec Back No Rest.
assert(TimeX:lower+1<=clock x)by lia.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
assert(LocalSite:reached driver head Yz a)
by exact(YlC _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
refine(proj2(Call pc u op NC Pc Visit Fetch Exec Back No LocalSite _)hp ws item next Hp X Y).
apply(YbLD a op);[|exact No|].
+ intros[[[Ar|B]|T]|Mem];apply Rest;unfold Ybio.
* now left.
* right;now left.
* right;right;now left.
* right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(lia)Lx Hist a op eq_refl LocalSite Fetch No Mem)].
+ intros Range;exact(YFs start a x(proj1 M)Visit eq_refl
(Fuel x Past On TimeX Hist a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
End Qy4.

Module QnE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoW Qk6 QiF QhR QpE QdA QY Qa1 Qbj QaE Qaj Qc6 QbE Qa5 QQ QaQ Qcy Qai QaH QJ QiS Qp8 QaR5 QN QG Qay Q6b Qaw QT Qau Qb4U QaN QcL Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Yb0N {F}(start head:state 64 F)lower(Live Extra:state 64 F->Prop):=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->live_history Live head x ->Live x ->Live y ->
Yq7 head(clock y) ->Extra x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
YbHo(dec_clock x)y j ->YAz y base /\YDJ x y credit.

Lemma YXL {F}(head:state 64 F)lower Live:
Yq7 head lower ->YjL head lower Live.
Proof.
intros Past x Prefix On Time _ a b _ _ _ _.
destruct(Past x Prefix On ltac:(lia))as(base & n & (G & ev & rec & E & _ & Al & _) & Cap).
split;[exists n;split;[exact G|unfold Ybzh;lia]|].
intros child H;unfold YD in H,E;rewrite E in H;injection H as <-;exact Al.
Qed.

Theorem Ydzr input ctxt s0 k head lower Live limit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yln(YcY head) ->lower<=limit ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->limit<clock x ->
live_history Live head x /\Yagv x) ->
(forall cut,lower<=cut ->YjL head cut Live ->
forall x,live_history Live head x ->Yal Yap x=true ->cut<clock x ->YbL start x) ->
Yb0N start head lower Live(YbL start) ->Yq7 head limit.
Proof.
intros D start M Root U P Seed Low Earlier Banks Due.
assert(Go:forall n cut,clock head<=cut+n ->limit<=cut ->meter_steps head cut).
{ induction n as[|n IH]using N.peano_ind;intros cut Bound Le.
- intros x y Past On Run Next Time.
pose proof(YaH _ _ _ _(Ycf head y
(QbE.prefix_next head x y Past On Run)));lia.
- pose proof(IH(cut+1)ltac:(lia)ltac:(lia))as Older.
pose proof(Ybhm head(cut+1)Seed Older)as Prev.
assert(LocalSteps:YaIc start head cut).
{ apply(YdfF input ctxt s0 k head cut D M Root
(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y(QbE.prefix_next head x y Pr On Run)Next ltac:(lia)))as H.
destruct(Yey4 Live head x y Pr On Run Next H)as(A & B).
refine(Due x y Pr On Run Next ltac:(lia) (proj1(Earlier x Pr On ltac:(lia)))A B
_ Bank Arena base credit Meter Cap j Work Pending).
rewrite Eq;exact Prev.
+ destruct(Older x y Pr On Run Next ltac:(lia)base credit Meter Cap)as(m & (Gas & Al) & Max).
split;[exact Al|intros e _ _ _ _;exists m;auto]. }
intros x y Pr On Run Next Time base credit Meter Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Banks(cut+1)ltac:(lia) (YXL head _ Live Prev)x
(proj1(Earlier x Pr On ltac:(lia)))On ltac:(lia))as Bank.
pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Pr))as At.
pose proof(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl At ltac:(lia))as Ar.
destruct(LocalSteps x y Pr On Run Next Time Bank Ar base credit Meter Cap)as(Al & Other).
destruct(Ydi0 start x y credit(path_mapped _ _ _ _ M At)Ar Bank Run(proj1 Meter)Other)as(m & Gas & Max).
exists m;exact(conj(conj Gas Al)Max). }
exact(Ybhm head limit Seed(Go(clock head)limit ltac:(lia) (N.le_refl _))).
Qed.
End QnE.

Module Q7N.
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
Import alignment.
Import Qc4 QcH QbM QdJ Qjj QbW Qac QjG QN Qaq Qar Qad Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qn8 QPc QOK QdU Qbx QcX.


Import Qnw Qlq Qmr QlH Qva Qgp.

Import QLR Qrh QmA QDz Qxe.

Import Qn2 QHk QQ.

 
Lemma Ykhj {F}(s t:state 64 F)dir bound hp top parts records zones ix:
YdE s dir(YOb bound) ->
YcF s hp dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->mapped s ->Yo t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall c l,Yea s hp dir parts records zones c l \/YV ix c l ->
forall a,YA c l a ->memory t a=memory s a) ->
YdE t dir(YOb bound).
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yo in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Ysr s hp dir).
pose proof(YJX _ _ _ _ _ _ Old)as Mini.
assert(Seen:YpX s dir(w2n bound)ps req zs ix).
{ exists hp;split;[exact Mini|split;[split;[|exact Idx]|auto]].
intros c l J;exact(Read c l(YFP _ _ _ _ _ _ _ _ _ _ Old J)). }
assert(W:forall c l,Yea s hp dir ps req zs c l ->
forall a,YA c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YFP _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YM6 s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I
ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & (R & Ix) & _).
exists stop,ps,req,zs;refine(conj New(conj R(conj Ix _))).
refine(Yc5Y s t hp dir ps req zs _ _ W).
intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.

Lemma Ykhi(s:S)dir bound:
YdE s dir(YOb bound) ->
(forall hp,Yo s hp ->w2n bound<=w2n hp) ->
YhR s(YcO(YOb bound)).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists)Low hp name Ptr G.
rewrite(proj1(proj2 D))in G;injection G as <-.
specialize(Low hp Ptr).
assert(Ext:forall p k,YOb bound p k ->YcO(YOb bound)hp p k).
{ unfold YcO,YOb;intros;split;lia. }
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(Ext p k(Read p k J)).
- intros ix N R p k J;exact(Ext p k(Idx ix N R p k J)).
- intros ad J k;exact(YCT s _ _ ad _ _ Ext(Lists ad J k)).
Qed.

Lemma Ykhh(s:S)dir bound:
YdE s dir(YOb bound) ->
Yx0 s dir(w2n bound) /\YPh s dir bound(dimword 64).
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
split;[exists h,ps,rs,zs;exact(conj D(conj Read Idx))|].
exists h,ps,rs,(YFI zs(fun _ _=>YOb bound)).
split;[exact(YaRa s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p & len & Bound & Lo & Hi)].
unfold YOb in Bound;left;lia.
Qed.
End Q7N.

Module Qaj2.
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
Import extra.
Import HostMemory.
Import Qig QcH QbwY QaIu Qah Qa1 Qbj Qc6 QbE Qa5 QQ Qab Qo7 QN Qaq Qar Qad.
Import Qbe1 QeW Qf3 QcX QbW Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qr6.
 
Theorem YeyC(head:S)lower tx packet old:
mapped head ->w2n tx<=w2n packet ->
(exists ws,YbR head tx ws old) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
exists ws item,YaA x ws item) ->
YcuF head lower packet ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
forall ws item,YaA x ws item ->Yo6 tx old item.
Proof.
intros M C(w0 & First)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp & _ & _ & _ & _ & New).
rewrite(Ybyq head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M(Ycf head a P))as Ma.
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(Y5l a b ws(Yv item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+ pose proof(YaGD a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qaj2.

Module Qbp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ QcjM QEJ Qi4 QtB Qvu.
Import Qye QHk QUW Qgp QhX Qbpj Qc3S QaRd QlT Qyn QbYM Qv9 QrX Qac QaR Qix QjG Qus Qas QaA Qaq.
Import HostMemory.
Import QbC Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yf7V(s t:S)dir tx:
Yl t=Yl s ->Yo1 s dir tx ->Yo1 t dir tx.
Proof.
intros E(L & h & ps & rs & zs & D & Gap).
split;[exact(Yzy s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(Yty s t h dir ps rs zs E D)|exact Gap].
Qed.

 
Theorem Yi6m(s:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)
msg fence first hp sources:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo1 s dir tx ->
YZ s bs tx msg fence first(fun b len=>owns b len \/Ydu sources b len) ->
(forall p k,Ydu sources p k ->w2n fence<=w2n p) ->
Yo s hp ->w2n msg+176<=w2n packet ->Ybx s msg ->
Yj1 s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp-w2n fence)
(Ydu sources).
Proof.
intros owns bytes Packet(Reads & h & ps & rs & zs & D & End)Tables Above Ptr Room(A & K).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & _).
pose proof(YbH0 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:YPh s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold YS in *;lia. }
split.
- exact(YgQz s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp
(Yc7x s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl))ltac:(lia)Ptr
(YeyA s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(YgeL s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)sources _ Above).
destruct Together as(top & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Limit) & _).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End Qbp8.

Module Qyo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qas QbC QqH QhX QdL QlT Qyn Qa5D QEJ Qac Qye Qbp8 QaR Qar QrX QHF Qad QauJ QF9.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YlU(t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop :=
YZ t bs tx msg fence first
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
memaddrs before=memaddrs t /\be before=be t /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).

Theorem YcTz(tailfin before b:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YlU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yf5 tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
YhU tailfin hp0 sources(Ydu sources) ->
Yo tailfin hp0 ->
(forall r,List.In r sources ->Yas r=32 ->
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) ->
(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
96<=bytes ->w2n msg+176<=w2n packet ->
YlH b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo1 before dir tx ->Ybx b msg ->
Yl b=Yl before ->
(forall p k,Ydu sources p k ->w2n packet+96<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydu sources).
Proof.
intros owns bytes(Tables & Db & Bb & Keep & Keys)Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yo before hp0)by(unfold Yo in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ Ydu sources p k).
pose proof(Ydcu tailfin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(YaxA tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.

assert(Above:forall p k,Ydu sources p k ->w2n packet+96<=w2n p).
{ intros p k(r & I & W & J);pose proof(YqX tailfin hp0 r p k(proj1(Rows r I W))J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(YdZX tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:Yo b hp0).
{ change(Yo(Yl b)hp0);rewrite Frame;exact Hb. }
refine(Yi6m b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources
Packet(Yf7V before b dir tx Frame Limits)
(Yui before b bs tx msg fence first ext Frame Eb)_ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End Qyo.

Module QAt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QZ QcjM QEJ Qac QaR Qaq Qi4 QtB QrX Qvu.
Open Scope N_scope.

 
Definition Yq5 {F}(t before:state 64 F)tx packet :=
Ykj t before tx /\
FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\
forall p len a,YS p len packet 96 ->YA p len a ->
memory before a=memory t a.

Lemma YakM {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:
YZ t bs tx msg fence first owns ->owns packet bytes ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs t ->be before=be t ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->
Yq5 t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
split.
- exact(conj Dom(conj Byte(YgHX t before bs tx msg fence first owns packet bytes
Tables Own Len ltac:(lia)ltac:(lia)Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap(Lo & Hi);apply Keep;intros i I E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YS in Gap;lia.
Qed.

Theorem YcTq {F}(t before b:state 64 F)tx packet hp outer sources:
Yq5 t before tx packet ->Yl b=Yl before ->
Yia t tx hp outer sources ->
YhU t hp sources(Ydu sources) ->
Yia b tx hp outer sources /\
((forall p len,Ydu sources p len ->YS p len packet 96) ->
YhU b hp sources(Ydu sources)).
Proof.
intros(Snap & Ts & Keep)Frame Directory Rows.
pose proof(YKW t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(YKW before b tx hp outer sources AtBefore
(YCo before before b tx Frame(YSI before tx))_).
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(YRe before b hp sources _ Frame _).
refine(Yalw t before hp sources _ Rows(proj1 Snap)(proj1(proj2 Snap))_).
intros p len a J;exact(Keep p len a(Clear p len J)).
Qed.

Lemma YbfR {F}(b mid:state 64 F)tx hp outer sources(Y:word 64->N->Prop):
Yia b tx hp outer sources ->
YhU b hp sources(Ydu sources) ->
Ykj b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) ->
(forall p len,Ydu sources p len ->Y p len) ->
Yb0(Ydu sources)b mid ->
Yia mid tx hp outer sources /\YhU mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(YKW b mid tx hp outer sources Directory Snap Ts)
(YayM b mid hp sources _ Y Rows(proj1 Snap)(proj1(proj2 Snap))Incl Keep)).
Qed.
End QAt.

Module QbUc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QbXP Qas QuV Qi0 QZ6 Qaoq Qr3 Qar.
Open Scope N_scope.

 
Theorem YeyT {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
(exists addr,YjE x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
exists address lo prior,w2n tx<=lo /\low<=lo /\
YqY x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\
YPF lo prior /\
Yb8w x prior(YgyR bs tx msg fence first x frames lo).
Proof.
intros(_ & _ & _ & address & old & prior & Lower & Live & Floor & Gap)
(addr & other & Second & High).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YdBt x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior other Live Second)
as(small & Meet & Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A & B);exact(N.max_lub _ _ _(Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R(proj1(proj1(Spec _)J))b len c k _ S).
destruct Ob as[A|(Above & Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End QbUc.

Module Qcl1.
Import QbUc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA QlV QcH Qos QalQ Qb9 Qpa Qbdt Qas QY Qep Qah QQ QgK Qo7 Qi0 QN Qaq Qar Qmd Qad.
Import QgD QdI QaO QuV Qa64 QaD Qf3 QZ6 Qaoq Qp7.
Import QcC Qr3 QaG.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yf77 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->YHF x y log ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
forall low,(exists addr,YjE x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
exists address lo,low<=lo /\

YatG bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first
(fun r=>forall ws item,YaA x ws item ->Yat(YV r)item)y lo.
Proof.
intros M Links(Before & After & Bo & Arr & _)Run Pass
Store low Extra.
pose proof Store as((ws & item & Gaps & Placed & Live & Rt) & _).
destruct(YeyT x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)
as(address & lo & prior & Lower & High & Rx & Floor & Gap).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & inner & _ & _ & Dir & _ & Tables & _).
pose proof Tables as(h & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(YeY3 x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Regs Before ltac:(lia)Run Rx)as Ry.
destruct(Yb8C y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L & Rows & Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,Yo x hp ->Ybb x hp row ->
YfM prior(Yv row) ->forall u j,YV row u j ->YS b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large].
- pose proof(proj1(YHH x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len
Rx Rt(or_intror(or_intror Seg))Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold YS in Clear|-*;tauto.
Qed.
End Qcl1.

Module Qta.
Import QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import QaA QlV QcH Qos QalQ Qb9 Qpa Qbdt Qas QY Qep Qah QQ QgK Qo7 Qi0 QN Qaq Qar Qmd Qad.
Import Qcl1 Qa64 QtB QrX QdL QqH Qoc QJ Qac QcC QdI Qf3 QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yso {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
Yo t hp0 /\Yia t tx hp0 outer sources /\
YhU t hp0 sources(Ydu sources) /\
(forall w q,YaA before w q ->Yat(Ydu sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yf5 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm /\
forall row,List.In row sources ->Yas row=32 ->
low<=w2n(Yv row) /\
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.

Definition Yanl {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
forall low,(exists addr,YjE x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->
Yso low t before bs pl rows n bo arr tx log buf msg fence first.

Lemma Yey2 {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
Yanl x t t bs pl rows n bo arr tx log buf msg fence first ->
(forall w q,YaA before w q ->YaA t w q) ->
Yanl x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h & outer & src & hp & o & f & a & Ptr & Dir & Ready & Clear & Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj(fun w q Q=>Clear w q(Back w q Q))Other)))).
Qed.

 
Theorem Yi6h {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:
mapped x ->Yau x ->YbH bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,ep) ->YHF x ep log ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(YoH,ep)=(None,fin) ->Yl t=Yl fin ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
YaA x ws item ->YaA t ws item ->
Yanl x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(Yf77 x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)
as(address & lo & Low & Live).
pose(Good:=fun r=>forall w q,YaA x w q ->Yat(YV r)q).
destruct(Yg3y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t lo
(or_intror(ex_intro _ ep(ex_intro _ fin(conj(YP _ _ _ _ Epi M)(conj Live(conj Root End)))))))
as(s & Safe & Mem & Dom & Byte & Heap).
destruct(YcAS bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t s lo Safe Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peers & Floor & Pair & Layout & Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,Yo s p ->Yo t p)by(unfold Yo;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k(r & I & W & S)B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P & Al & Lim & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(Yqk s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout
(H _ P)Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
+ now rewrite Bs,Bs0.
+ now rewrite Ts,Ts0.
+ intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High & Clear & _);split;[lia|exact Clear].
Qed.
End Qta.

Module Qais.
Import Qlq Q7N.
Import Qye QHk.
Import QqZ.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcH QaIu Qlb Qax Qa1 Qbj Qcu QbO Qct Qc6 QbE Qa5 QaQ QfC Qf1 Qao QJ Qbe1 Qo7 QaS Qft Qaa QN.
Import Qab Qew Qah QbM Qcy Qgp QiS QdJ Qad Qaq QQ Qac Qae Qul Qaf QjG QlH Qar.
Import Qnw QaZa QZs Qi0 Qbdt QalQ Qpa Qep Qas Qoc QqQ QEJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Q8z.

 
End Qais.

Module QbKU.
Import Qlq Q7N.
Import Qeu.
Import Qa1n QqQ.
Import Q4F.
Import QdM QbDY.
Import QuV.
Import Qye QHk.
Import Qta.
Import QqZ.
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
Import QaA QgD QcH QalQ Qf3 Qb9 Qpa QaRe Qas QdI QQO Qv2 Qbj Qaj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qab QJ Qac QgK Qabi QiS Qje QbZj Qi0 QbUb QqQ QN QG Qad QcC.
Import Q8z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ycx7 {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->YbH bs tx log bo arr floor ->Yau x ->
Yfm bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->
Yau ep /\Ykh ep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Yb1 x ep bs tx msg fence first /\
YjD x ep /\YHF x ep log /\
exists ws item,YaA x ws item /\YaA ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
pose proof State as(_ & _ & _ & _ & (hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits) & _).
assert(Reg:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:Yau ep /\YjD x ep /\YHF x ep log /\Yb1 x ep bs tx msg fence first).
{ destruct Parts as(Callee & High & Groups & Pass).
destruct(YllX x ep bs pl rows n bo arr tx log buf msg fence first frames M(proj1 Bounds)Low Run
High Groups Pass H)as(A & B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(Y7I x ep(proj1 M)Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ split;[exact(Yb8 x ep Eq Links)|].
exact(conj(Ymc x ep Eq)(conj(pass_frame x ep log Eq)(Ya1 x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Fe Links)Bounds
(Y6v x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_ & LastLinks & High & Move & Groups).
split;[exact(Yb8 last ep Fl LastLinks)|].
split;[|split].
- exact(Yn3 x e ep(Ymc x e Fe)(Yn3 e last ep High(Ymc last ep Fl))).
- apply(Yaba x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold Yo in *;
rewrite(f_equal(@globals 64 F)Fe:globals e=globals x)in P;exact P)
(Ybr9 x e log b len extra Fe G))as(Next & Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal(@memory 64 F)Fe:memory e=memory x)].
- exact(YeA x e ep _ _ _ _ _(Ya1 x e _ _ _ _ _ Fe)
(YeA e last ep _ _ _ _ _ Move(Ya1 last ep _ _ _ _ _ Fl))).
Qed.


Import Qais Qnw QZs QEJ.
Import HostMemory.
End QbKU.

Module Qc7q.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcP Qar Qad Qcb.
Open Scope N_scope.

 
Lemma Ygpb {F}(s:state 64 F)bs tx msg fence first other top
(base extra:word 64->N->Prop):
YaR s bs tx msg fence first base ->
YaR s bs tx msg other top extra ->
YaR s bs tx msg fence first(fun b len=>base b len \/extra b len).
Proof.
intros(h & os & fs & ws & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & R & W & Group & ND & Bounds)
(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wr & G & _ & Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->Yay s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->Yay s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Yt9 s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Yt9 s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Yt9 s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k[X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len[X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End Qc7q.

Module QcwN.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA QlV Qh0 QCy Qas QY QT Qkj QU Qb7 Qan QaD QFx QaQ Qfc QmN Qbt Qai QJ Qcn Qac QgK QeW Qaxc QclY QcP Qcl Qft Qaa QN Qaq Qar QG Qaz QbJ QdE QcX.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yhe8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists en after last frame msg te fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en /\
reached Ycl en Yax after /\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\
opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\
Yc8 after frame msg /\YfK after msg bs /\
(exists before returned out entry,
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX before /\
Ya before(strlit "out")out /\Yl before=Yl returned /\
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry /\
reached Ybe entry Ycl en /\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(YE bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world /\YaA sys world item /\
YbR after tx world item /\Yb7 after world bs /\
(forall b len,YV item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YS log YH b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YsB bs tx msg item /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\
exists finish,YAL true after finish last(ValWord frame)) \/
exists u fin,reached Yax after Ycq u /\
evaluate(Ycq,u)=(Some(panSem.Return(ValWord frame)),fin) /\Yl last=Yl fin /\
YaR u bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\
YbR u tx world item /\Yb7 u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(Yhe5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & after & last & frame & msg & te & fence & first & En & At & Ret & Time & Names & Layout & Packet &
Link & Empty & _ & Handle & Input & Caller & tx & log & buf & Bound & Log & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Group & Records & Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
 
refine(Yjql input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)
D Sys(Yn _ _ _ _ _ _ En At)Prior Saved _ Time Layout Link Empty Input Handle Group
(conj Lo Bound)ltac:(lia) (proj1(proj1 Cat))Work Cached Pl _(Prefix _ _)Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n YF)by(vm_compute;discriminate);lia.
Qed.
End QcwN.

Module QalJ.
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
Import QaA QbHc QlV Q8w Qas QT QU Qb7 Qan Qcc QaE QbG0 QaQ Qcy Qai QeG Q4B Qaf QagQ QJ QaW QeW Qc7q QaxA Qi0 QcwN QcP Qcl Qft QcY Qaa QN QaaO QG Qaz QZd QU5.
Import QbwY Qac.
Import QcH QcX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YblH input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
YcR launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycq launch driver head ->
(exists tailfin final rv,
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
evaluate(driver,head)=(Some(panSem.Return rv),final) /\Yl tailfin=Yl final) /\
(forall packet:word 64,w2n tx<=w2n packet ->YaCR head packet) /\
(exists w q,YaA sys w q /\YbR head tx w q) /\
forall address,YFl head tx log address ->YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as C.
destruct(Yhe8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & other & last & frame & m & te & lower0 & top & En & Child & Ret & Time & (_ & M) & Layout & Packet &
Link & Empty & Handle & Input & Caller & tx0 & log0 & buf0 & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Tables & Records & Cases).
assert(other=after).
{ apply(YLP sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(YpP other)).
- exact(Yn _ _ _ _ _ _ Tail(YpP after)). }
subst other;unfold Ya in M,Msg;rewrite Msg in M;injection M as <-.
rewrite Log in J;injection J as <-.
destruct Cases as[(Fail & _)|(u & z & Launch & Body & Back & Own & W & P)].
{ destruct(YaU1 after head(YN _ _ C _ _ Tail)(Yn _ _ _ _ _ _ At Head))as(post & Prepared).
destruct(YaQG after post(YN _ _ C _ _ Tail)Prepared)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(YaSs sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof Own as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite Ts in T0;injection T0 as <-.
assert(Cover:YaR launch bs tx msg fence first
(Yma world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
{ apply(Ygpb launch bs tx msg fence first lower0 top _ _ Group).
exact(YzY launch bs tx msg lower0 top _(YnD world item)(fun _ _ R=>or_intror R)Own). }
assert(U:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)
by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(YgJM input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item
D U S(Yn _ _ _ _ _ _ Sys Site)Tm Active Cover Quiet P W Call Base(conj Lo Bound)Records
(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h & final & out & Visit & Drive & End & CHead & Storage).
pose proof(YVj sys h head C(Yn _ _ _ _ _ _ Site Visit)(Yn _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(YdKu head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.

Theorem Ylto input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
YcR launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycq launch driver head ->
YFl head tx log address ->YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(YblH input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head)))address Seed Root Fields ev rec tail Chain).
Qed.
End QalJ.

Module Qa7k.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaA QbHc QbR QCy Qas QY QT Qah Qkj Qb7 QLk Q8I Qan QaE Qa20 QclH QbG0 QaQ Qa6 Qfc QmN Qai QfU Q6h QeG Qaf QagQ QJ QaW Qag Qcwt Qcl Qft Qaa QN QaaO QG QU5.
Import Qac QdH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key(strlit "ts")Yar7 Yax=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfdd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached Ycq launch driver head ->
(forall msg te buf fence first,opened_child_layout after child ->Yj after child 112=Word msg ->
Yg4 after msg te ->YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YfK after msg bs ->Yc8 after child msg ->
w2n YF<=w2n bs ->Yah bs tx ->
forall depth dispatch ended v,reached preparation after YaX depth ->
Yx depth=Yx after ->reached YaX depth YaF dispatch ->
Yl dispatch=Yl depth ->
evaluate(YaF,dispatch)=(Some(panSem.Return v),ended) ->YIW dispatch ended tx) ->
exists address,YFl head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ M _ _ Sys)as C.
pose proof(YN _ _ C _ _ Tail)as A.
destruct(Ygbb input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & Floor & Order).
assert(other=after).
{ apply(YLP sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(YpP other)).
- exact(Yn _ _ _ _ _ _ Tail(YpP after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(Ydm5 after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & _)].
{ destruct(YaU1 after head A(Yn _ _ _ _ _ _ At Head))as(q & Hit).
destruct(YaQG after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(YaSs sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yam _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(YQs start out after sys _ _ M Out(Yn _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(Yhf5 input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link
Empty Tables Fields(Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End Qa7k.

Module QaiL.
Import Qeu.
Import Q4F.
Import QdM.
Import Qta.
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
Import QaA QcH Q8w QbR Qas QT QU Qb7 Qk7 Qbj QaE QaD QbE Qa5 QaQ Qcy Qai QeG QJ QaW Qac Qv0 QgK QeW Qaj1 QbKU QiS Qs3 Qje QalJ Qa7k Qcl Qft QcY Qaa QN QaaO QG Qaz QcC.
Import Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YaOy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbO sys bo arr pl rows n bs cell ->YdZ start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax after ->
Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
YD launch child ->YjC launch child ->
YcR launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
reached Ycq launch driver head ->
w2n cell+8<=w2n bs ->
YmQ head ->Y15 head ->YHx head ->
w2n log+QaD.YH<=w2n tx /\
(lower<=clock head ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,YFl head tx log address).
{ refine(Yfdd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(Yey0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))as Visit.
assert(U1:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(YeRC input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Visit U1 P1 ltac:(lia)Root Place Fields
(Ylto input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End QaiL.

Module QbD0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qgj QcH Qho QaIu QaK Qdi Qa1 Qbj Qca Qak QbE Qa5 QaQ QaH QcO QJ Qac QaFp QaWj QiS QvV Qje Qo7 QaBb QN Qar QG Qay Qad.
Import Ql0 Q2T.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem Yi6V(Live:S->Prop):
YcsO start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
YcTD start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean & Op).
split.
- intro C;destruct(Clean C)as(Store & Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store & Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End QbD0.

Module Qah2.
Import QqZ.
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
Import extra.
Import HostMemory.
Import Qig QcH QbwY QaIu Qah Qa1 Qbj Qc6 QbE Qa5 QQ Qab Qo7 QN Qaq Qar Qad.
Import Qbe1 QeW Qf3 QcX QbW Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qr6 QD3 Quz Qn8.

Lemma YcS7 bs buf item(arr:word 64):
88<=w2n bs ->w2n bs<=w2n arr ->YiD bs buf item ->
forall p k,Ydz(Ydr arr)item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k(Seg & High).
specialize(Gap p k Seg);pose proof(Yaau arr ltac:(lia));lia.
Qed.

 
Theorem YeyB(start sys head:S)lower bs arr tx packet(buf:word 64):
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
YdZ start sys bs arr ->
(forall h w q,Yo sys h ->YbR sys h w q ->YiD bs buf q) ->
(exists w q,YaA sys w q /\YbR head tx w q) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
exists ws item,YaA x ws item) ->
YcuF head lower packet ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
forall ws item,YaA x ws item ->YmG bs arr tx packet item /\YiD bs buf item.
Proof.
intros M Low Ord Arr Before After(h & w & q & H & Work & Cache & Placed & Layout)Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:YdZ start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(Yi4q start sys head lower bs base tx packet M Low ltac:(lia)ltac:(lia)After
Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End Qah2.

Module Quc.
Import Qnb.
Import Qlq Q7N.
Import Qeu.
Import Q4F.
Import QdM.
Import Qo7 Qaj2.
Import Qyo.
Import Qye QHk.
Import QAt.
Import Qta.
Import QqZ.
Import Qnw QZs.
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
Import QaA Qb9 Q8w QbR Qas QT QU QdI Qb7 Qk7 Qan Qbj Qaj QbE Qa5 QQ QaQ Qai QeG QJ QgK QeW QaiL QbD0 QaWj Qur Qp8 QjU QiS Qgd Qs3 QvV Qacv Qvw QkL Qcl Qft QcY Qaa QaG QaR QN QG Qaz QbJ QcC.
Import Qhq QtQ.
Import QbQ QaE Qac.
Import Qi0 QnF.
Import QaD Qab Qxc QoQ Qul Qje.
Import Qr6 QcH.
Import Qais.
Import Qah2 QcX Qad.
Import Q8z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YaOz input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
YjL head lower Live ->
YiM head msg owns ->
(forall x,reached driver head Ycc x ->Ybt x log) ->
(forall x,Live x ->YZ x bs tx msg fence first owns /\
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\Yau x) ->
(forall x,live_history Live head x ->Yal Yap x=true ->lower<=clock x ->
YgT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
Yp0 start lower ->YXS start lower ->
Yakw head lower bs tx msg fence first Live ->
Yf1 start(high+1) ->Yvc start high ->
Y8v start head lower bs tx msg fence first Live /\
Yblo head(lower+1)Live /\
YcTD start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
YcsO start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
Yah3 start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Packets:Y8v start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:Yblo head(lower+1)Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(Yab(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YD in E,ActiveAt.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in ActiveAt;injection ActiveAt as <-;exact Buf. }
pose proof(Yblp input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))as Actions.
pose proof(YfQ3 input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site(N.le_refl _)U P Bound Geo Front Query Journal Tables(fun x H O T=>Heads x H O ltac:(unfold lower;lia))Light LaunchReady Regions Actions)as Main.
pose proof(Yi6V start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(YcTC start head lower bs pl rows n bo arr tx log buf msg fence first Live
M Fuel Buff Writers)as(Rest & Move).
pose proof(Yb3D input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Quc.

Module Qtw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD BBCopy QVb Qvh QoW Qatc Qvi Qj2 QiF QhR QEj QFj QqP QcGz Qve Qas QY QT Qke Qau QeJ Qan Qga QcK QaK Qdi Qa1 Qbj Qca QaE Qm4 Qc6 QaD QbE Qa5 QQ QaQ QbS Qcy Qbp Qab QlB Qai QaH QJ Qac Qag QnE QjU QiS Qmz Qaa QN QG Qay Qet Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.

Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yac4(start head:S)lower(Inv Extra:S->Prop) (pending:S->S->N->Prop):=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->
Yq7 head(clock y) ->Extra x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
pending(dec_clock x)y j ->YAz y base /\YDJ x y credit.

Theorem Yi4e input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yac4 start head lower Inv Active(fun s t j=>Ydds s t j bs tx) ->
Yb0N start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order) & Target & J).
destruct(Yir start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
destruct(J Prefix Lx(dec_clock x)eq_refl)as(Tables & _ & _ & _ & Warm & Core & _).
pose proof(Yiw _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(Yad _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YffQ _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).

refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YeA0 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
}
assert(Other:Ydgi(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YcrJ _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).

refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(Yhz x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yej x en ev Eq Buf)as Ben.
assert(Aen:Y7 en)by(change(Y7(Yl en));rewrite Frame;exact Arena).
pose proof(proj1(YpZ x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Yub en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32 & H64 & Limit & _).
exact(YarU start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen(Ybo _ _ _)H64 Limit ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)Call).
}
destruct(classical_dec(YbM(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(Yc8F(dec_clock x)y j bs tx))as[Rest|Hit].
+ clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(YP0 op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).

refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(YpZ x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(Ydgd op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D M Sys(Yn _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yej x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
+ pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as <-;contradiction. }
pose proof(Yn _ _ _ _ _ _ Root(Ycf head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).

refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YD x a)by(change(YD(Yl x)a);rewrite <-Frame;exact A).
destruct(Ready a Ax)as(cm & target & Lim & Ptr & Tgt & Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yj;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(Ye51 input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl)))
(Yjw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qtw.

Module QxV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QoW Qqx Qj2 QhR QEj QqP QaKE Qto Qve QdA Qas QT QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QbE Qa5 QQ QaQ Qcy Qbp Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import Quy QiF Qtw QjU QiS Qje Qi0 Qau QgK QlB QJf.

Theorem Yi6t input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
(forall cut,lower<=cut ->Yq7 head cut ->
forall x,live_history Inv head x ->Yal Yap x=true ->cut<clock x ->
Yhu bs pl rows n bo arr tx log buf msg fence first x) ->
Yac4 start head lower Inv Active(fun s t j=>Yca9 s t j bs tx) ->
Yac4 start head lower Inv Active(fun s t j=>Ydds s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(Yad _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Loop.
pose proof(Yn _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_ & _ & _ & _ & Warm & _).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
assert(Iter:reached main sys YU(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YaWd input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower
D M Base Sys(Yn _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P
_ Fe Call).
pose proof(Cache(clock y)ltac:(lia)Past x Hist On ltac:(lia)ev rec tail Cs)as Stored.
pose proof(proj1(YiB bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(YnJ input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Caller Owner Kb)
as(_ & ws & item & _ & Workspaces & _ & _ & _ & CacheEn & Apart).
exists ws,item;exact(conj Workspaces(conj Apart(YcD en(Yl en)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl CacheEn))).
Qed.
End QxV.

Module Qbe3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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

Import Qbe QaHY QaYP QaFS QaH3 QbdA QbeL QbeS Qa69 Qaqw Qiw QY QT Q3k QRi Qel Qfq Qb8 Qt5 QaK QZ Qap QbV QaE QbQ Qaj QaiY QGB Qij QaV Qqw QatO Qj9 Qsb QaE8 QaBq QQ QbZ Qab Qd7 QJ Qac Qag Qis Qaa QN Qa3 QG Qbh QgS Qaz Qby Qa9U.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yfby {F}(s h t:state 64 F)ev rec kb bs lower r:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbRu s h ev rec lower ->
qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->qbb s ev rec t /\spendable t ev<=spendable h ev /\
(forall w,YJz ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x /\spendable x ev<=spendable h ev /\
(forall w,YJz ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(YEG opcode h P YRd Yaet M _ _ _ YbQC r t(conj Live(conj(N.le_refl _) (fun _ _ _=>eq_refl)))Run _).
- intros x y Mx Eq D B(Q & Old & Protected);split;[exact(YoF s x y ev rec Eq Q)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L(Q & Old & Protected)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(YoF s x z ev rec(Yf6 _ NoCalls q Read x z o(YcV _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(Ycyp x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Ydan h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(Ydan h x z ev q o w(proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(YLH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Q & Old & Protected)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yaet in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(YoF s x z ev rec Eq Q)|unfold spendable,Ybh,Yj;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+ split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(Ycbv x z ev f args body ls rt o Mx Fr(proj1(proj1(proj1(proj1 Q))))Gas En Body Flow w Away). }
exact(N.le_trans _ _ _(YdYB x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply Ymf in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YTY opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
* exact(Yau6 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
* exact(YaAb opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YbQD f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z /\memory z addr=memory x addr).
{ intros addr A.
pose proof(Ycz x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(Ywn guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G & Words).
split;[|apply Words;right;lia].
refine(YBb s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)(proj1 Mx) (All _ _ At)
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
split;[|apply Words;right;lia].
refine(YBb s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G & Words).
exact(conj(YBb s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(YLH x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good || contradiction.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yhdp input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->Ydby lower s ev rec ->
(YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) /\
(forall w,YJz ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->
Yen ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yclo input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yaf r ->
qbb s ev rec z /\spendable z ev<=spendable h ev /\
(forall w,YJz ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Yfby s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(Ye9J Yz s s t ev rec(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & Pay & _).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(Yg9F Yz s s t ev rec w(reached_root _ _)Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & _ & Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End Qbe3.

Module Qw1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QoW Qqx Qj2 QhR QEj QqP QaKE Qto Qve QdA Qas QT QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QbE Qa5 QQ QaQ Qcy Qbp Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import Quy QiF Qtw QjU QiS Qje Qi0 Qau QgK QlB QJf.

Import Qab Qo3 BBPc Qho Qbdz Qjf Qgd QZP Qec Qsq Qbe3 Qb8 QbQ.
Import ListNotations.

Definition Yezf(s t:state 64 HostMemory.HostMemory)j bs tx:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Theorem Yf8d input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
Yb3 start lower ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yac4 start head lower Inv Active(fun s t j=>Yezf s t j bs tx) ->
Yac4 start head lower Inv Active(fun s t j=>Yca9 s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[Ydhu List.In]in In;cbn[List.In];intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(Ycf head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Root Loop)as At.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_ & _ & _ & _ & Warm & _).
assert(Inside:reached driver head YU(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(YajZ _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
assert(NoPrice:~Yer a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Ybik b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yfi)by(rewrite Code;cbn[Yfi List.In];do 6 right;left;reflexivity).
pose proof(YAn(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower(N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Yn _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Ye9K start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
change(en=a)in Exact;subst en.
assert(Memory:Ywo(lower+1)a ev rec)by(exact(Cells ev rec(proj1 A)Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(Yhdp input ctxt s0 k a u ev rec(lower+1)D Caller Fe Call ltac:(lia) (proj1 A)_ Fr Gap _).
- change(Yab(Yl a)ev);rewrite Frame;exact Buf.
- exact(Yat1 input ctxt s0 k a ev rec(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Caller(proj1 A)Fr L Memory).
Qed.
End Qw1.

Module QxR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Import QcO Qkf Qtw Qw1 QjU QiS Qmz Qlr QkL Qot Qlc QaR QlB QiD QEj.

Definition YeyE(s t:state 64 HostMemory.HostMemory)j:=
YbM s t j \/ (~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\ ~Ytl s b /\
List.In(w2n b)[240;241;242;244;245;250;255]).

Theorem Yi6K input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns(Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YiM head msg owns ->
(forall x,Inv x ->YZ x bs tx msg fence first owns) ->
let Active:=YgT start head bs pl rows n bo arr tx log buf msg fence first Inv in
Yac4 start head lower Inv Active YeyE ->
Yac4 start head lower Inv Active(fun s t j=>Yezf s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order0) & Targets & J).
destruct(Yir start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Prefix))as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
destruct(YeF x On)as(w & G & Pos & Tick).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(J Prefix Lx en Frame)as(T & Sponge & _ & _ & (child & r & aa & ak & Fr & Small & Gap & St & L) & Core & Links & _).
pose proof(Yiw _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(YtR head x bs tx msg fence first ev owns Query(Tables x Lx)
(YtT head bs msg x ev rec tail(proj1 Targets)Cs Missing)). }
destruct(Target)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Yb4 en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YQl x en bs tx msg fence first target _ A).
apply(Yt6 x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Yfb input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite <-Code in Fe.
exact(Yg3N input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)
ltac:(unfold Yj;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix)Sponge U P Fe Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QxR.
