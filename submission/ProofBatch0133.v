From Candidate Require Import ProofBatch0070 ProofBatch0061 ProofBatch0054 ProofBatch0055 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0056 ProofBatch0057 ProofBatch0132 ProofBatch0075 ProofBatch0113 ProofBatch0078 ProofBatch0125 ProofBatch0126 ProofBatch0090 ProofBatch0119 ProofBatch0072 ProofBatch0059 ProofBatch0111 ProofBatch0069 ProofBatch0068 ProofBatch0045 ProofBatch0041 ProofBatch0026 ProofBatch0010 ProofBatch0005 ProofBatch0105 ProofBatch0062 ProofBatch0095 ProofBatch0104 ProofBatch0065 ProofBatch0080 ProofBatch0116 ProofBatch0103 ProofBatch0079 ProofBatch0067 ProofBatch0058 ProofBatch0092 ProofBatch0091 ProofBatch0114 ProofBatch0074 ProofBatch0077 ProofBatch0019 ProofBatch0112 ProofBatch0093 ProofBatch0071 ProofBatch0115 ProofBatch0063 ProofBatch0064 ProofBatch0100 ProofBatch0122 ProofBatch0082 ProofBatch0084 ProofBatch0121 ProofBatch0089 ProofBatch0123 ProofBatch0098 ProofBatch0085 ProofBatch0097 ProofBatch0127 ProofBatch0081 ProofBatch0066 ProofBatch0128 ProofBatch0129 ProofBatch0086 ProofBatch0076 ProofBatch0107 ProofBatch0073 ProofBatch0130 ProofBatch0083 ProofBatch0120 ProofBatch0118 ProofBatch0088 ProofBatch0101 ProofBatch0124 ProofBatch0096 ProofBatch0131 ProofBatch0099 ProofBatch0087 ProofBatch0102 ProofBatch0094 ProofBatch0060 ProofBatch0109 ProofBatch0004 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.
Module QceG.
Import Qavd Qlg QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QZ Qf0 Qcq QaI Qgl Qjw QbN Qck Qvu QbG Qce6 Qce7 QqW Qahn Qb0X QceC.
Import QdR.
Import Qp3 Qxj QceF QUW Qdw Qb2 QT Qdp Qan Qex QND QQ QpE Qai Qaf QJ Qac Qqt QeT QCJ Qcdz Qaa QN QG QTK QcHL QcHP QSM Qam.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qdg Qdm QeG QH6 QH1 QG4 QA9 QHv QG2 QG5 Qo9 QmT QiV QdJ Qao Qc2y.
 
Definition Yim3(start b:state 64 HostMemory.HostMemory)lower:=forall ls rv fin,let sys:=set_locals ls(dec_clock b)in
YyB YkW b sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->Yeez sys bo ->List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,Ya b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->YP1 start sys lower cell/\
(forall u v,reached body sys Yfb u ->evaluate(Ybm,u)=(None,v) ->memory v cell=memory u cell).
End QceG.
Module QceH.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qahn Qii Qrh Qa4 Qcz Qgc Qgn Qae Qad QiQ Qcy Qag ProtectedGlobal QU Qai Qaj Qav Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qavd Qlg Qb2 QeR Qan QqW Qce7.
 
Theorem Yim4 input ctxt s0 k sys key cell p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord cell) ->reached body sys p s ->exists nib,FLOOKUP(globals s)YaH=Some(ValWord nib) /\
w2n nib+64<=w2n cell/\w2n YG<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ydaf start sys key M(Yae _ _ _ D)Root K)as(x&post&nib&_&Nib&Nlo&Sp&_&Post&Lookup&_).
rewrite Bind in Lookup;injection Lookup as<-.
pose proof(YP _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yh)by(rewrite<-(Ylt _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yal _ _(proj1 nibble_key_checked)YC1 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
Theorem Yim5 input ctxt s0 k sys key cell lower en last hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord cell) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys after_block_read en ->Yo en hp ->w2n hp<=w2n Yz ->w2n cell+8<=w2n hp ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(Yim4 input ctxt s0 k sys key cell _ en D Root K Bind At)as(nib&Nib&Lo&Sp).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Site)as C.
apply(YjW en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End QceH.
Module QceI.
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qa7 Qcy Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qave QfJ Qavg QHA Qcq QeR Qaq Qcm Qaz Qbv Qae QZ Qb2 Qgn Qgc Qcz QaM QceH QqW Qbs.
Theorem Yim6 input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbR sys bo arr pl rows n bs cell ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall name,List.In name Yt8 ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yim4 input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)as(nib0&N0&Nlow&Sponge).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:YB base len cell).
{ unfold YB,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n cell)by(left;lia).
refine(proj2(YeHP bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st cell=memory en cell)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(Yim5 input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold YB in W;lia)Witness TimeZ).
Qed.
End QceI.
Module QceJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qob QCi Qez Qb1 Qar QB1 Q6s Qga Qjz QMr Qnm QiH Qap QaH Qbl QbT Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QTi QavG QFo QacU QtD QZ QlP Qky Qi0 QBc Qcc Qag Qc0 Qa6 Qcm Qbf Qgr Qb3 Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Import QavH Qavh QfJ Qb2 Qca.
Import QceI QqW.
Theorem Yim7 input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(Yan post msg 152 first/\Ydf post child msg) /\
YaT post bs tx msg fence first owns/\
forall name,List.In name Yt8 ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycg s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YEq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YEL s msg bs Inputs)Run)as(call&end_&recipient&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
rewrite TargetWord in Word;injection Word as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Ywu,call)=(Ydy raised rv,end_))in R.
destruct(YEN raised YaI s call end_ _ _ _ _ _ _ _ target rv(proj1 Mc) (YhT(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaT ent bs tx msg fence first owns).
{ change(YaT(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base&len&Region&W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:Ygd ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YAk s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeGd input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YAk ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yan post msg 152 first/\Ydf post child msg).
{ assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yal _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yts child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(Yoe ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YRJ ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(Yim6 input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys(Yn _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut keyName Member BindCell)as Saved.
change(memory(Yl post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(Yl ent)cell=memory s cell);now rewrite En,Same.
Qed.
End QceJ.
Module QceK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavD QavF QtD QTi Qa6 QZC Qga Qavn QE9 Qob QrH Qbv QavC Qtx Qqq Qfc QD1 Qav QAI Qbo QbJ QgG Qavm QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB Qaf Qab Qaa Qb2 Qavl Qave Qgc Qgn QaM Qbs Qcm QaZ Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qb1 Qaz QA4 Qavo Qavn Qavm QE9 Qcm Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
 
Import Qbph QceH QqW.
Theorem Yim8 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Ydo(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YB base len a ->(exists name,List.In name Yt8/\FLOOKUP(globals sys)name=Some(ValWord a)) ->reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(YeHV bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0&os&fs&Hp&_&Hi&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Region)as(_&_&Top).
destruct Low as(name&Member&Bind).
exact(Yim5 input ctxt s0 k sys name a lower en last h0 v
D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia)End Ct'). }
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeGX input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yim9 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Ydo(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YB base len a ->(exists name,List.In name Yt8/\FLOOKUP(globals sys)name=Some(ValWord a)) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\memory z a=memory s a).
{ apply(Yim8 input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a
Cover CellFit BufFit KeyFit D Owned Region Word Low Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\memory mid a=memory b a ->Catalog t/\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yoe b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ pose proof Group as(h0&os&fs&Hp0&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as<-.
destruct(Bounds base len Region)as(_&_&Limit);apply Keep;destruct Word;lia. }
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeFi b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem YimA input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Ydo(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YB base len a0 ->(exists name,List.In name Yt8/\FLOOKUP(globals sys)name=Some(ValWord a0)) ->
(w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\memory mid a0=memory s a0).
{ apply(Yim9 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0
Cover CellFit BufFit ltac:(lia)D Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo7 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(Yh52 code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Result.
change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End QceK.
Module QceL.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH QacA Qac1 QacH QZC QTi QCP Qar Qbl Qt4 QbY Qavo Qavp QtD QFo QaF Qga Qky QacW Qb2 Qbs Qap QacE QY QceK QqW.
Theorem YimB input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:let owns:=Yah parent key stop in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Ykt copied ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YF dispatch child ->YdT child ->YH child ->Yj dispatch child 112=Word msg ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yan copied msg 152 first ->Ydf copied child msg ->YaT copied bs tx msg fence first owns ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YB base len a ->
(exists name,List.In name Yt8/\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->88<=w2n a ->w2n a+8<=w2n msg ->evaluate(Ykt,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab&Ec&Wc&Fd);rewrite(proj2 First)in Fd;injection Fd as<-.
assert(Slot:Yan copied child 168 first)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h&old&fresh&warm&Hp&_&Max&BsEnd&TxEnd&GapF&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88/\len=w2n msg-88 ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YG)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YrX key stop parent Al Gap)]).
destruct(YeHa copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)as(warmed&fin&Warm&TailRun&Back&Kw&Gw&Cw&WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(Yn _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last0&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YOD:=ex)in*end.
assert(Tm:lower<=clock ef).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YOD)by(exact(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YOD eq_refl(conj Gw Cw))).
pose proof(YimA input ctxt s0 k out sys dispatch YOD ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D(or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region)Word Above Apart Out Sys Scope(Yn _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in*end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(Yn _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yl last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QceL.
Module QceM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qob QCi Qez Qb1 Qar QB1 Q6s Qga Qjz QMr Qnm QiH Qap QaH Qbl QbT Qan Qaz QY Qac QaB Qai QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QTi QavG QFo QacU QtD QZ QlP Qky Qi0 QBc Qcc Qag Qc0 Qa6 Qcm Qbf Qgr Qb3 Qaq Qbq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation ext:= (Yi guestFn_ext_code_of).
Import QavH Qavh QfJ Qb2 Qca.
Import Qavi Qavj Qavq Qavg Qob QrH QaF QbY Qav QceJ QceL QqW Qbs.
Theorem YimC input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yj s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->forall name,List.In name Yt8 ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n YG<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Ms);apply(Ycg s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Yim7 input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)as(post&last&val&Next&Tail&End&Msg&Code&Gr&Cat& (Slot&Wh) &Ready&Prefix).
pose proof(YaO _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yl t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite<-(Prefix name Member Bind).
refine(YeHS start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(fun x=>x=cell)M(Yae _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs&PlLow&PlEnd&_) & (index&previous_heap&key0&j&owner&tab&_&Key0&_&_&_&LogStart&LogEnd&BoEnd&_) &_&_).
destruct(Yo7 input ctxt s0 k out _ sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key0;injection Key0 as<-.
pose proof(Yvg input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
assert(W:YB base len cell).
{ unfold YB,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n cell)by(left;lia).
exact(YimB input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W(ex_intro _ name(conj Member Bind))Apart Above L Copy).
Qed.
End QceM.
Module QceN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav3 Qav7 Qav9 QavH Qca Qez Qb1 Qar QB1 Qe2 Qe9 Qga Qjz QD9 Qacf Qace QaiU QY Qbl QbY QbN Qbr QaK Qa6 QbT Qai QaB Qac QaV Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QavP QavQ QavR QavV QaF Qav Qbf QQw QaA Qc0 QbF QFo Q5P QavM QtD QaH Qky Qyp Qi0 QlP QZ Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QavX Qmi Qan Qa6 QaV QavY Qap QavU QaF QBZ Qdj Qad QavZ QaM Qavr QfJ Qb2 Qob QrH Qave QceM QqW.
Theorem YimD input ctxt s0 k b out sys lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->lower<=clock(snd(evaluate(body,sys))) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->w2n YG<=w2n cell ->
(exists name,List.In name Yt8/\FLOOKUP(globals sys)name=Some(ValWord cell)) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->memory t cell=memory s cell) ->YeH4 sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp(name&Mem&Bind)U P Prepared.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
refine(YeH6 input ctxt s0 k sys lower bs pl rows n bo arr cell(fun a=>a=cell)D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo7 input ctxt s0 k out body sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(YaE _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeHD input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)as(nib&Nib&Nlow&Sponge&PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(YimC input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out(Yn _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End QceN.
Module QceO.
Import QaM Qab QbWe QJi Qca Qaj Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbF Qar Qai QbT Qe9 QaK QU Qaa Qac QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
 
Import QaK Qb4n Qb2.
 
Import Qbq3 Qbq5 Qc2y QavX QVO QbnR QY QavY QaV.
Theorem YimE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay actual ->Ya actual(strlit "msg")message ->evaluate(Yay,actual)=(Some(panSem.Return(ValWord frame)),final) ->w2n cell+8<=w2n message ->YeH4 sys lower bs pl rows n bo arr cell(fun a=>a=cell) ->YP1 start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Yh5X input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh5b input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(Cs:code sys=Yh)by exact(YP _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YNi;[exact Cs|eapply Yn;[exact Here|apply Yqy]|exact(Yn _ _ _ _ _ _ Body(Yn _ _ _ _ _ _ TailAt(Yqy after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _<-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as<-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaO _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yj after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover(Yn _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa ltac:(destruct Ca as(hp&parts&records&zones&CD&CT&CI&CF&Bound&Regions&Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj(proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads))))))))cell eq_refl Low)as Keep.
assert(en=process)by exact(YeH3 sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _<-.
change(memory(Yl mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End QceO.
Module QceP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Import Qahn QqW Qce7 Qav.
Theorem YimF input ctxt s0 k b sys lower key addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Yl sys=Yl b ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord addr) ->exists bo arr pl rows n bs,Ya b(strlit "pl")pl/\
w2n YG<=w2n addr/\w2n addr+24<=w2n bs/\YbR b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(YeHE input ctxt s0 k sys lower D Sys Time U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YfH start b b'(proj1 M)At At')as<-.
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
destruct(Ydaf start sys key M(Yae _ _ _ D)Sys Member)as(x&post&nib&_&_&_&Above&_&_&Lookup&_).
rewrite Bind in Lookup;injection Lookup as<-.
destruct(Yilr input ctxt s0 k sys addr key D Sys Member Bind)as(b0&B0&High).
change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as<-.
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmG input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key0&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(YyU first b bo arr pl rows n bs addr(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End QceP.
Module QceQ.
Import Qb87 Qb86 QcC6 Q7K QbXK QcBt QbWe QJi QceH QlU QdD Qcz Qbp7 Qfo Qbp6 Qpp Qxf QZ Qkm Qbok Qb7A Q8G Qbnq QU QHn QTT QmA Qe7 Q8N QkD QbK Qb5S QbRC QbQG Qp6 Qc20 Qb81 QEI QEd Qag QeE QbP Q62 Qc89 Qb83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbF Qc0 Qar Qeg Qb4 Qai QbT QbN Qe9 QY QaK QU QaF Qac QN QT QJ QG Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb4Z Qbpw QaK Qb4 Qb52 Q6H.
Import Qc20 Qxq FrameIterationWork QaJ QmY Qhr Qb5K.
Import QN Qb4n Qe9 Qb2 Qc3T Qvx Q8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QG Qac QT QJ QbT.
Open Scope N_scope.
Import QaA QY Qar QbF QU QbN QgV Qck QfJ QJ.
Import alignment.
Import Qx2 QfG Qai.
Import panLang.
Import Qx2 QMm Qae.
Import QyD QCs Qvx QaR.
 
Import QA8 QwU Qr7 Qai Qyz.
Import list.
Import pan_commonProps.
Import Qae Qys QaA QU QT QJ QY QaR Qar.
Import Base.
Import words alignment.
Import QT QU Qac QJ Qae.
Import QbF QaA QG QfG QgV Qar Qvx QboG.
Import QyD QaR QsS Qyz Qx2 QwU Qu4 QsT QA8 QY Qc30 Qxq QmY QmA Q8G Qys Qea Qt6 QND QaD0 QbN Qr7.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qc5U Qc5Y.
 
Import Qb5W Qc33 Qaf QTK Qdw QaiB Qc5Z Qca Qan QG Qaa Qab Qaj Qb5l Qcr Qr2 Qb80 QaV Qc5b Qav Qay9 Qc5X Qbq9 QbqA Qvv QaW QaQ QZ Qaq Qc5c QEd Qb7p Qc5P Qc8A QOl QbpN QbpM Qas Qc95 QmY QQ Qac.
Import QceN QceO Qaw6 QZ1 Qb4n Qad QaM Qc96 QceP QceG Q9w QcBZ Qc2z Q64 QaK QqW.
Theorem YimG input ctxt s0 k beacon lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV beacon ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yim3 start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YimF input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)as(bo&arr&pl&rows&n&bs&Local&Sp&High&Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(YhdZ input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
destruct(YhTZ input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
assert(Watched:Yf2A head bs pl bo cell).
{ destruct(Yim4 input ctxt s0 k sys key cell driver head D Root Member Bind(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head)))as(nib&Ni&Gap&Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(Yf29 input ctxt s0 k sys driver head key cell D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))Member Bind)|].
intros x X;rewrite Ni in X;injection X as<-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(YaE _ _ _ _ First);lia).
destruct(YXx start beacon lower M(Yae _ _ _ D)U P Beacon Tb)as(pre&Rpre&ToB&BeB&_).
destruct(YXN input ctxt s0 k lower D U P pre Rpre
ltac:(pose proof(YaE _ _ _ _ ToB);lia))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhTL input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(YgQv YkW sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(Yhi7 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell(be+n2w 32)%w rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root))as(_&Driver& (_&_&_&en&done&IncSite&Ev1&Keep) &_).
pose proof(Driver head endrun ret(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))Drive cell Watched)as DriveCell.
split.
- destruct(Y6D start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
pose proof HeadGroup as(h&_&_&_&_&_&Hi&Tx&Fe&Fm&Mf&Top&_).
change(w2n Yz)with scratchStart in Hi.
apply(YimE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(Yeud sys bo arr pl rows n bs cell Pair)as S.
refine(YimD input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell
D Beacon Local Out Site ltac:(rewrite Run;exact Time)S Cell Sp(ex_intro _ key(conj Member Bind))U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(YeHq input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame
D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)as(x&y&r&SiteX&Ex&Back&_&Words).
assert(x=head)by(exact(YXh sys x head(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)
(Yn _ _ _ _ _ _ Scope SiteX)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _<-.
change(memory(Yl t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(YGo sys u before(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)Here Tail).
assert(u=en)by exact(YGo sys u en(YP _ start(proj1 M)_ _ Root)Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as<-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(Yim4 input ctxt s0 k sys key cell sys_body sys D Root Member Bind(reached_root _ _))as(nib0&Ni&Gap&_).
rewrite(Ykk input ctxt s0 k sys sys_body sys D Root(reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as<-;exact Gap.
Qed.
End QceQ.
Module QceR.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qee QY QcNK QcNH QcM1 Qav Qb0 Qlx Qan QaJ Qap QbK Qaj Qwo QgB QbEM QbEN Qcd Quu QpP QQ Qab Qai QJ Qac Qah QcNX QcOh Qaa QN QdC QG Qea QlH QaW Qau QHs Qkd Q6I Qhe QU Qbn QcOk QcOL Qt7.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QvH QcNH Q6I QcNG Qea QlH QaW QkY QyZ Qcw QbK QaF QcNK QdC QcNC QU7 QcNL QcNM QcMj Qkd QcNE QcNB QcMZ QwO QcOO QcN1 QcLS QcLR QcLc QcMs QcLn QcMo QcMe QcLW QcLm QcLx QcMr QcMg.
 
Lemma YimH input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->forall d e,reached YA a(Yfj d)e ->Yl e=Yl a ->YIJ d e ev rec.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YON input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiA5 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9z input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Yfj d)e YbF en ->forall w,reached YbF en YgO w ->Yi9t a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(Yi9y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y4H a e msg Ea Init))). }
assert(Both:forall h,reached(Yfj d)e YcT h ->tail_active h ->forall w last v,reached YcT h YhV w ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")v),last) ->Yi4e w).
{ intros h V(child&r&Stack)w last ex Sc Fault.
destruct(Yi8o d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached YbF en YgO b ->evaluate(YtS,b)=(None,s) ->Yi9f a s).
{ intros b s R RunW;exact(Yi9u a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YiA7 input ctxt s0 k lower a u en h YcT D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(YiA8 input ctxt s0 k lower a u h w last actual r ex D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
}
assert(Commits:forall en branch t,reached(Yfj d)e YbF en ->reached YbF en branch t ->(branch=gc_col \/branch=YcT) ->Yi9d t).
{ intros en branch t V R Arms.
refine(Yi9k input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms _).
intros w s Hit RunW.
exact(Yi9u a w s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))
(Ready en V w Hit)RunW). }
assert(Forget:forall en,YJF a en ev bs tx msg fence first ->Y5Y en ev bs tx msg fence first).
{ intros en(p&rs&n0&b&ar&lg&bu&sp&F&A&E&L&R&S&O&N&H&B0&W&_).
exists p,rs,n0,b,ar,lg,bu,sp;repeat first[assumption|split]. }
assert(Reads:forall en w,reached(Yfj d)e YbF en ->reached YbF en YgO w ->Yi50 w ev/\Yi53 w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8Y input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Forget en(Warm Le))Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y4H a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Yfj d)e YbF en ->reached YbF en branch t ->
(branch=gc_col \/branch=YcT) ->Yi8u t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi92 input ctxt s0 k lower a u en t branch D U P Site(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi93 w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(Yi9e t true(path_mapped _ _ _ _ Men Hit) (Commits en _ _ AtG Hit(or_introl eq_refl)))). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi58 w ev Mw Seed)|]].
exact(Yi5g input ctxt s0 k lower a u w ev D U P Site(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;split.
{ destruct(Yi8o d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcT AtG Hit(or_intror eq_refl))(Yi9e h false(path_mapped _ _ _ _ Me AtH) (Commits en _ _ AtG Hit(or_intror eq_refl)))). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4j input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))Body Low Fr Gap(Both h AtH ActiveTail w last ex R Fault)Iw Fault). }
split;[exact Inputs|split].
- intros h AtH w last ex Act Sc Fault;exact(Both h AtH Act w last ex Sc Fault).
- exact(YiCx input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
Qed.
End QceR.
Module QceS.
Import QgB QAh Qdo.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qee Qar QY QT Qes Qlx Qan QaJ Qf1 QbK Qaj QaD Qrs QQ QbO Qab Qai QJ Qb8 Qac QcXn QcXo QcOW QcXr QwO QcOl Qny QhD QeN Qaa QN QkC QG Qaz Qt7 Qea QlH QaW Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Import QceR Qb5 QhF Qcx Ql9 QaR Qcu Qcr Qb0 Qap QaU QyZ Qkd Q6I Qhe QU Qbn Qah.
Local Opaque evaluate guestAst Yh.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
 
Lemma YimI input ctxt s0 k lower(a u e t:RunState)d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Y7 a bs tx msg fence first owns ->Yax a ->YeV a fl ev aa ak ->Ybg a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached YA a(Yfj d)e ->Yl e=Yl a ->evaluate(Yfj d,e)=(r,t) ->Yaf r ->YIJ d e ev rec/\
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152) /\
(Ycl t \/
(exists w last,reached YA a YhV w/\evaluate(YhV,w)=(None,last) /\Yl t=Yl last)).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target R Tables Rows Child Journal At Eq Run Flow.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Tables bs tx Bs Ts)as(Fields&TxRows&_).
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybp;exact(f_equal panSem.Word(proj1 Child)). }
assert(Init:YjQ a msg 152).
{ intros h0 P0.
destruct(YxR a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybp|exact Ra]. }
pose proof(YimH input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq)as Ctx.
pose proof(proj2(YiDz input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq))as Sender.
refine(conj Ctx(conj Sender _)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YiDT input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low
Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|(_&_&h&z&w&last&Visit&_&_&_&Sc&_&Call&Exit)].
- left;destruct(YeX t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))).
- right;exists w,last;exact(conj(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Sc))(conj Call Exit)).
Qed.
End QceS.
Module QceT.
Import QaV Qbsv Qpv.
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
Import Qbd8 Qbcu Qhe QPy Q5T QQF Qbd6 QbfQ Qee QCu Qbd7 Qbcq Qbd5 QY QT Qc7 Qa2 Qb0 QjA Qcx QcZ QZ QbD Qap QjW Qbg QbV QaF QaP Qvc QtM QQ QbO QiZ Qgp Qx9 Qo1 Qab QjN QJ Qac Qah QoD QiW Qkl QN QdC Qa8 Qxv Qks QIe Qae Qbo Qau QbfS QxN Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY QlO QOq QbFF QoB QMi Qj4 Qcx Qby Qam.
Local Opaque evaluate Yh guestAst.
Local Example child_start_cap:excludes_site YDc neutral(Yi guestFn_frame_start)=true/\
check_live false(Yi guestFn_frame_start)=true/\Yqq(Yi guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YimJ input ctxt s0 k lower head last child rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)head ->mapped head ->Ya5 head child rec ->YH child ->w2n rec+104<=w2n child ->scratchStart<=w2n rec ->Yj head child 112=panSem.Word msg ->Yyw head child rec msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya5 last child rec.
Proof.
intros D start Init Root M(Ev&Cur&Em&Placed)Fr Gap Lo Ptr Mode U P Time Run.
destruct(YhBD input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A&C&_&Keep).
refine(conj A(conj C(conj(Ytt _ head last _ _ Em Run)_))).
apply(YfBP head last child Placed).
+intros a Field.
destruct(Yevg child rec a Fr Gap Field)as(Away&High).
refine(Keep a ltac:(lia) (or_intror High)_ Away).
destruct Field as(i&Off&Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(CapInit:Yd8(w2n child)(globals head))by(exists fp,top;auto).
destruct(YY7 _ head last _ _(proj1 M)Ex Live CapSafe CapInit Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YXR=Some(ValWord f))in Fptr.
rewrite(Yb6C(Yi guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YXR in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YimK input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Ybo s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Ybo,s))) ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->Ygdi false s t ev rec ->YAb s ->Ycl t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yyw entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(At:reached QG.entry_call(set_clock k s0) (Yi guestFn_frame_start)entry)by exact(Yn _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya5 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YfBP opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(Yh7 final t child cr Final(YimJ input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End QceT.
Module QceU.
Import QU QaV Qbsv Qpv.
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
Import Qbd8 Qbcu Qhe QPy Q5T QQF Qbd6 QbfQ Qee QCu Qbd7 Qbcq Qbd5 QY QT Qc7 Qa2 Qb0 QjA Qcx QcZ QZ QbD Qap QjW Qbg QbV QaF QaP Qvc QtM QQ QbO QiZ Qgp Qx9 Qo1 Qab QjN QJ Qac Qah QoD QiW Qkl QN QdC Qa8 Qxv Qks QIe Qae Qbo Qau QbfS QxN Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qao QZ1 Qcw Qai Qau QbFE Qce QdZ QaF QbG QbD Qap QZ Qac QkT Qag QlN Qcr QaK Qav Qaa QY QlO QOq QbFF QoB QMi Qj4 Qcx Qby Qam.
Local Opaque evaluate Yh guestAst.
Local Example child_start_cap:excludes_site YDc neutral(Yi guestFn_frame_start)=true/\
check_live false(Yi guestFn_frame_start)=true/\Yqq(Yi guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qcx QOq Qo1 Qmv QcZ Qce QceT.
Lemma YimL {F}(op opened entry:state 64 F)ev rec m child cr:mapped op ->Y8 op ->Ybh op ->YF op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya op(strlit "msg")m ->Ya op(strlit "kind")(n2w 2) ->evaluate(Yi guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YI1 cr a ->memory entry a=memory opened a) ->YH child ->Ybh entry ->Ya5 entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp&fp&top& (_&Fe&Se) &_&_&_&Low&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as<-.
pose proof(YGE op opened ev m fp m _ _ M Ev Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybp op m 120)Run)as CodeRoom.
pose proof(YG7 op opened _ M Arena Run Logic.I)as Post.
destruct(YT0 op opened ev(n2w 2)m fp m _ _ M Em Ev(ex_intro _ rec Prev)Kind Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybp op m 120)CodeRoom Run Post)as(cc&cr0& [= <-] &_&Cur0&Bottom&Gap&Placed&_).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as<-.
refine(conj Act(conj Cur(conj Empty _))).
apply(YfBP opened entry child Placed).
- intros a Field;apply Other.
destruct(Yevg child cr0 a Fr Gap Field)as(_&Bound).
intros(i&L&Eq);subst a.
pose proof(w2n_lt child);rewrite Yq in Bound by lia;lia.
- destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite G;exists f,top;auto.
Qed.
End QceU.
Module QceV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QoF QaA QgJ QbA QgK QbP Qar Qd8 Qag Qb4A Qdz QdW QaJ Qa7 QayX QCC Qd6 QQ Qab Qcr QJ Qwh QcN Qayc QqS QRu Qbh QaI QN Qaq QG Qaz Qbv Qfj Qae QbDb Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YimM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->let Live:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u in
Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End(_&_&_&TxEnd&Low)Live(Reg&Links).
assert(Keys:forall key,List.In key YiF ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YGt s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlR;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(YMZ s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Yc1 s hp owns items ->forall a,Yh8 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet6 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YV in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(Ycw s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(Yzp s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yet0 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Ynk _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yu2 s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YB in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yde s hp ix b len Ready Seg).
unfold YB in C;apply W;lia.
Qed.
End QceV.
Module QceW.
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
Import QaA Qb8q Qb8H Qbd QSn Qadd QcK QY QT QU Qsq Qp2 QQ Qb9 Qade Qoy QI9 Qb8E Qbh QaI QaR QN Qaq Qas QnQ QaQ QuY Qae Qa3 Qbq QaW Qcp.
Open Scope N_scope.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Local Opaque evaluate Yh guestAst.
Import QbN7 QbP QeE Qag Qd6 QfO QcZZ Qlz QcTn QcN Qayc Qcu.
 
Theorem YimN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)r hp key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yax s ->Ye4 dir(w2n arr+128) (w2n tx)owns s ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YfyP r hp key ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax t/\Ye4 dir(w2n arr+128) (w2n tx)owns t.
Proof.
intros BsOwn TxOwn FenceOwn M(Group&Catalog)Links Covered Slot Row H Q ArgD Key Val Run.
destruct(YfyQ s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn
M Group Slot Row H Q ArgD Key Val Run)as(Post&W&_&top&Pt&Grow).
pose proof Group as(h0&old&fresh&warm&L).
change(YGt s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(Yc3 s hp h0 H Ptr)as E;subst h0.
destruct(YfyO s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YB in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2W(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Ykr s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run b len a
Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell). }
pose proof(YB9 s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(Yar(strlit "bal_accounts")Yhr _(setter,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
pose proof(Names(Yag false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
pose proof(Yc3 s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(Yidr s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix
M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
- exact(YiPr s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow(eq_trans(Names _(or_introl eq_refl))Bs)(eq_trans(Names _(or_intror(or_introl eq_refl)))Ts)Dom Byte Links).
- refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp top parts records zones ix
Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
Qed.
End QceW.
Module QceX.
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
Import Qmf QaA QaB Qjt QbHN QbW3 QbN7 Qar QY QT Q2P QU QC1 Qcx QZ Qap QaF QQ QbO QSw Qbl Qac Qby QiI Qbm Ql9 QaR QN Qaq Qas QcY QhO Qae Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Import QceW QcN Qlz QiL Qgf Qcu.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)owns s.
Lemma warm_frame s t:Yl t=Yl s ->Active s ->Active t.
Proof.
intros Same(Reg&Links&Read).
exact(conj(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)
(conj(Ycc s t Same Links)(YnB _ _ _ _ s t Same Read))).
Qed.
Lemma YimO(s t:state 64 F)ev r hp addr ret:YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(warm_frame fin t(eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg&Links&Read0).
exact(YimN en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
r hp addr(n2w 1)rv BsR TxR MsgR Men Reg Links Read0(or_introl S152)
(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp(or_introl(or_intror(conj High Fit)))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma YimP(s t:state 64 F)ev r hp addr c ret:YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame fin u Inner).
exact(YimO en fin ev r hp addr rv Fr M Ev S168(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma YimQ(s t o:state 64 F)root stack ev rec tail l(builder:Qar.builder_region)a b c ck:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame z t Ft).
exact(YimP en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(warm_frame s en eq_refl Init)).
Qed.
End Warm.
End QceX.
Module QceY.
Import QSn Qag QnQ QkO QeE QbP.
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
Import list.
Import QaA QgJ QbgV Qb6 QbHl QbHr QbHm QbHn QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QbNM Qh2 QaU Qor QFY QjX QrR QcJz QdE QQ Qa6 QgH Qbb Qfb Qaw Q2A Qxn Qab QaC QdT Qao QJ Qac QcKR Qby QiI QaI Qm3 QaR QN Qaq Qas SiteTracker QEL Qaz Qbv QFs QaQ Qae Qay Qad.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import QceV QceW QceX QcZq Qlz QcN Qcu Qdz Qar Qgf.
Lemma YimR {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall x len,YS bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->let Active:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yax s/\Ye4 dir(w2n arr+128) (w2n tx)sel s in
Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active(Rc&Lc&Reads).
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:YfyP b hp(YE bs)).
{ right;refine(YeeK hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Ie:Active e).
{ destruct(YimM c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Journal(conj Rc Lc))as(R&L).
refine(conj R(conj L(YMu dir tx(w2n arr+128)sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(Yag false))G1).
- intros p len O Lo Hi x(Lx&_);apply U1;right;lia. }
destruct Ie as(Re0&Le&Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(YimN e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2
BsO TxO FenceO Me Re0 Le(YOA e dir _ _ sel owns Incl Read) (or_intror Field)Tb2 Hp Q T K V Run2)as(Ru&Lu&Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final(conj Ru(conj Lu Cu)))as(Rf&Lf&_).
refine(conj Rf(conj Lf(YnB _ _ _ _ u2 _ Final _))).
destruct(YfyQ e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me(proj1 Re0)
(or_intror Field)Tb2 Hp Q T K V Run2)as(_&Words&_&top&Pt&Grow).
pose proof(YB9 e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel e u2 Me Read _ Dom Byte _(Names(Yag false)ltac:(cbn;tauto))_).
- intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exists top;auto.
- refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_htab_set,e)(proj1 Me)_ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x(Incl p len O)Cell).
Qed.
End QceY.
Module QceZ.
Import QaA Qgf Qar QZ Qac Qwh QY Q38 Qqb Qms QcVq QzJ.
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
Import QgJ QbI Qbe QaB QDN QbN0 QbHo QbEj QbMy Qd0 Qar QT QU QtW QdI QIS Qsq Qvl Qr8 QmI Qh2 QaD QQ Qa6 Qbb Qaw Qab QFp QiF Qaf Qao QbLA QJ Qgl QcVp Qdo Qaa QaI QN SiteTracker QG Qaz Qbv QFs Qae Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Import list.
Import alist.
Import Q2T Q4p Qdz QcN QiL Qcu QdB QgJ Qb3 QaQ QaW QbF Qaq.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Lemma YtB(s t:state 64 F):Yl t=Yl s ->G s ->G t.
Proof.
intros Same(R&W);split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Ycc s t Same W)].
Qed.
Lemma YimS(s:state 64 F):G s ->Yb6 52 owns(YE bs).
Proof.
intros(R&_).
set(key:=YE bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply QgJ.active_key_region).
pose proof(proj1 R)as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YB;rewrite(YnA key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem YimT(start u t:state 64 F)f rest ret:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")(YE bs) ->Ybt u log ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(proj1(proj1 Gu))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YtB u en eq_refl Gu)as(Reg&Links).
apply(YtB z(empty_locals(set_locals(locals u)z))eq_refl).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
destruct(YidZ en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)val v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Member(N.le_refl _)Slot Mut(YimS u Gu)T K V Reg Body Links)as(R&W&_);exact(conj R W).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
destruct(Yida en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R&W&_);exact(conj R W).
Qed.
End Driver.
End QceZ.
Module Qcea.
Import QaA Qgf Qar QZ Qac Qwh QY Q38 QCY Qbo QceZ QzJ.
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
Import QgJ QbI Qbe QaB QDN QbN0 QbHo QbEj QbMy Qd0 Qar QT QU QtW QdI QIS Qsq Qvl Qr8 QmI Qh2 QaD QQ Qa6 Qbb Qaw Qab QFp QiF Qaf Qao QbLA QJ Qgl QcVp Qdo Qaa QaI QN SiteTracker QG Qaz Qbv QFs Qae Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Import list.
Import alist.
Import Q2T Q4p Qdz QcN QiL Qcu QdB QgJ Qb3 QaQ QaW QbF Qaq.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Theorem YimU(start e t:state 64 F)ret:mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->Ybt e log ->G e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At(Early&After)KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_&JB&BA&AT&_).
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(Own:owns(YE bs)64)by(apply Cover;left;left;apply QgJ.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:Ybt x2 log)by(unfold Ybt;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(YE bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(Yhq4 e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(YE bs)52 M(proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom)))Early ltac:(lia)Own
Gx(eq_trans Dom2 D1) (eq_trans B2 B1)W).
- refine(YMZ e x2 bs tx msg fence first h h owns(YE bs)64 0 R Hp
ltac:(unfold Yo;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)_ _(eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl)_(proj2 Init)).
+now rewrite Gx.
+now rewrite Gx.
+intros a _ _ Away;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-G ?last=>apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(YimT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2(strlit "jdel") []ret
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)K2 N2 R2 Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&AllocRoom&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(top:=Yab h(n2w 32))in*.
assert(G5all:globals x5=globals x2|+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold Yo;rewrite Gx;exact Hp.
- unfold Yo;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,Yab;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(YgM x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top(path_mapped _ _ _ _ M(Yac _ _ _ _ L2)) (proj1 R2) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Step _ _);apply RestG;discriminate.
- exact(YtM x2 x5 bs tx msg fence first owns h top(proj1(proj1 R2))Step(proj2 R2)). }
assert(N5:Ybt x5 log).
{ unfold Ybt;rewrite !RestG by discriminate;exact N2. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with|-_/\Yax ?last=>apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(YimT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4(strlit "jset") [Var Local(strlit "v")]ret
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End Qcea.
Module Qceb.
Import Qar.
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
Import list.
Import QaA QgJ QbgV Qb6 QbHl QbHr QbHm QbHn QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QbNM Qh2 QaU Qor QFY QjX QrR QcJz QdE QQ Qa6 QgH Qbb Qfb Qaw Q2A Qxn Qab QaC QdT Qao QJ Qac QcKR Qby QiI QaI Qm3 QaR QN Qaq Qas SiteTracker QEL Qaz Qbv QFs QaQ Qae Qay Qad.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import QceV QceY Qlz QcZq QbP QceZ Qcea QcN Qcu Qdz QbF Qms Qwh Qb4C Qfo QGZ QGc QaI Qac.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=F).
Theorem YimV(h x z:state 64 F)ev rec kb a b site f args body ls rt r:let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YhzR f=true ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n(YE bs)+64<=w2n arr+128 ->f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(Sub:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;apply Cover;now left).
assert(RM:Yao x bs pl rows n bo arr tx log builder msg fence first)by(exact(Yej x bs tx msg fence first _ owns(proj1(proj1 Rx))Sub)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Above:globals z=globals x ->
(forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(YMu dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yo;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);apply Words;lia. }
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
unfold YhzR in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywr guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(Gl&W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yet8 x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YMZ x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(Gl&_&_&_&W&_).
split;[exact(YimM x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(YimR c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order(YhM x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(YnB _ _ _ _ x c eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+contradiction.
Qed.
End Driver.
End Qceb.
Module Qcec.
Import QeE Qar QQZ QcVt Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Qij QbVj Q37 Qo3 QY Qag Qh7 QZ Qap Qye QaD QaU QQ Qi2 Qxn Qao QJ QDt QqA QN Qdv QG Qae Qam Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QoF Qms QcW5 Qceb QceZ QcZq Qlz Qar QcN Qcu Qdz QbF Qae Qad Qac Qaq.
Import QceV Qb4C Qwh QOZ Q8e QbP.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u.
Let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory).
Definition YD5(x:S):=G x/\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YimW(x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->YD5 x ->YD5 y.
Proof.
intros Mx D B Keys W(Rx&C).
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
refine(YMu dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia.
Qed.
Lemma YimX x y:mapped x ->Yln x y ->YD5 x ->YD5 y.
Proof.
intros M(Gl&D&B&W);exact(YimW x y M D B ltac:(intros;now rewrite Gl)W).
Qed.
Context(cacheTag:YgB).
Lemma YimY(start x t h:S)ev rec ws kb X site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\(YD5 x ->YD5 t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
split.
- exact(YiZ6 cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After(conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
-
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YimW x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+exact(K key A).
+refine(Yar(strlit "bal_accounts")Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yda,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End Qcec.
Module Qced.
Import Qb8d Qb8e Qb8S Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL Qb3K QiG Qb8R Qb4J Qcp QaxY.
Theorem YimZ(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Y8m s dst key ->Yj s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp/\Yx row=dst/\YaP t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf3p s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf3o s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yf3n s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Ywc parts hp top)in*.
set(new:=YdD item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YA2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yx item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YUA t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf3A s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yx item))in Same;congruence.
+unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YV in*;tauto.
++split;[exact IndexBuf|split;[exact(YY8 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycx parts records zones b len ->Ycx more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycx parts records zones packet(w2n stop-w2n packet) ->Ycx more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer6 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.
End Qced.
Module Qcee.
Import QiI Qhe Qee Qb6 Q2P Qgf Qced QZi Qbiw Qb8e Qm5 Qwh Qb8g Qcu.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Theorem Yima {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->(YcL bs key \/Ycb s bs tx msg fence first key) ->
(forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yax s ->reg t/\Yax t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof Ptr as H.
destruct(YyK entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yx8 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YYF commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:Yax en).
{ refine(YMZ s en bs tx msg fence first h top owns log YJ 0(proj1 R)H Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:Yb8 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(YdY en bs tx msg fence first both extra(fun b len I=>or_introl I)_).
exact(YVB s en bs tx msg fence first h top both log(YqH s bs tx msg fence first extra owns Rt(proj1 R))H Top Al Span Before After(or_intror Jown)
(Nm _(or_introl eq_refl))(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write). }
assert(Qen:(YcL bs key \/Ycb en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(Yca s en _ _ _ _ _ _ Entries New)]. }
assert(Query:Y8m en tab key).
{ pose proof(proj1 Ren)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Te&_).
destruct(proj1(proj2(L bs tx Bs Te))YvG Member)as(hr&r&Pr&Sr&Tr).
change(Yj en tx 16=Word(Yx r))in Sr.
assert(A:Yx r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(YimZ false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YvG tab key val v owns
Base Me Ren Member ltac:(cbn;tauto||intuition discriminate)Query Field T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
split;[exact(Ygb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(Ycc fin t End).
exact(Yf3u en fin bs tx msg fence first owns false YvG tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Field Me T K V(or_introl Query)Exec).
Qed.
End Qcee.
Module Qcef.
Import Qcee QcZT Qbiy Qm5 QG Qaa.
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
Import QaA Qgf Qar QT QFQ QFt QU Qdz QbF QQ Qab QdB QJ QaV QCY Q2T QcN QiL QZJ QKZ Qae Qbo QaW QCI Qcu Qaq Qac QbKu QbLa QaR QiI Qad.
Open Scope N_scope.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem Yimb input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)commit en ->let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->(Yb6 20 owns key \/YcL bs key) ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->Ybt en log ->YbO bs tx log bo arr floor ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D Root base reg Map Key Q Base Room(J&Cap)Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s/\Yax s).
refine(YZX en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyK en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx8 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym9 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo&Hi&Arr&Tx&Floor).
exact(Yima en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map At Key(or_introl Sep)Base R Lo ltac:(lia)ltac:(lia)ltac:(lia) (proj1 Names)(proj2 Names)Eval W). }
destruct(YidZ u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YXE tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YXE;cbn[List.In];tauto)ltac:(unfold YXE;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+pose proof(Ym9 en u commit clear_storage(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h&_&_&_&_&_&_&Gap&_&_&_&_&Bs&Ts&_).
destruct(Ygs8 input ctxt s0 k u clear_storage u bs tx log D(Yn _ _ _ _ _ _ Root At)(reached_root _ _)Bs Ts(proj1 Names)Gap)as(Buf&End).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value(path_mapped _ _ _ _ Map At)Base Room Names Geo Buf ltac:(lia)Yz(or_intror(N.le_refl _))R Eval ltac:(lia)W)).
Qed.
End Qcef.
Module Qceg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3R Qcy Q9l QOv QdN Qbu Qbe QcD Qah Qac Qaa QJ Qao QaV Qbn QaU QgI QQ QG Qaf Qab Qbo Qae QcN QaR QbP QU QN QT Qaw Qad QTE Qb3h QxK QHU QdT Qam Qa2 Qag ProtectedGlobal QwG QcR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q1W.
 
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Theorem Yimc(root:prog 64)
(Checked:YeN Ylr(phrase_tree_check YTa Y7e 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry(Yi guestFn_acct_empty)s/\
exists v,evaluate(Yi guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->registered call ->Q call ->Q z/\registered z/\forall a,watch a ->memory z a=memory call a) ->
(forall body x z v,(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->(forall body x z v,(body=after_block_read \/body=Yi guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s/\registered s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe& (Gr&Cat) &W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y7e f=true ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y7e in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs&R&K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbN root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y1j(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y1i call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbI k _(Ybx k 5) (Yi guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YgM call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YTa q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaX r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y0S in Match;subst q.
destruct(Y2B x z r(YP _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yd0 root entry P root).
{ apply(YZR root entry P Ylr(phrase_tree_check YTa Y7e 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(Ydq no_reads Yhb p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbN root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YeqU root entry P lower YTa Y7e M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
End Registration.
End Qceg.
Module Qceh.
Import QcN QiG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMZ Qb8d QbMa QbMc Qb81 Qbd QSn QbP Qar QkS Qep Qm0 QZE QcK QY QT Qa2 QU QbF QZ Qcm QQ Qw5 Qa9 Qbs Qb9 Qn0 QaI Qaq Qas Qf6 QaQ Qae Qa3 Qbq QaW Qcj QbMb.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Theorem Yimd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Ybs s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) ->YfxP s bs tx dst ->YfxK s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ybs t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YfxR s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Packet&IndexGap).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(YfxQ s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(YfxM s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YfxO s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem)
(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Ywc parts hp top)in*.
set(new:=YdD item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YA2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YV in*;tauto.
++split;[exact IndexBuf|split;[exact(YY8 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycx parts records zones b len ->Ycx more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
destruct Packet as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End Qceh.
Module Qcei.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
 
Lemma Yime {F}(s:state 64 F)bs tx msg fence first owns dst key:Y7 s bs tx msg fence first owns ->Yax s ->
(Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->Y8m s dst key.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_&Fields&hb&br&Pb&Sb&Rb&Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h&q&P&S&Tr).
change(Yj s tx 8=Word(Yx q))in S.
rewrite S in T;injection T as<-.
destruct(Ybn s tx tx_rows fresh spec Tx I)as(pre&r&post&Eq& (_&Field) &Width&_).
change(Yj s tx 8=Word(Yx r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 s hp h r q(proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as<-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.
Theorem Yimf {F} deploy(Source:YU4 deploy)(en:state 64 F)lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg ->
(forall(call:state 64 F)dst,Y7 call bs tx msg fence first owns ->Yax call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y8m call dst arg) ->forall site args x body ls rt r z,reached deploy en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax call ->Yax z/\
Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qaq.YB b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerH deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y20 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf3u call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(Yimd call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live _(YfxL call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(Y20 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf3u call z bs tx msg fence first owns true YaF
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(Yimd call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live(or_introl Slot) (YfxL call owns dst arg Q)Dst Key Val Ev).
Qed.
End Qcei.
Module Qcej.
Import HostMemory.
Import Qb8e QZ QY Qad Qceg Qcei QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yimg(Choice:YU4 deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yax call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y8m call dst key) ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(Yimc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGF.pre_getter_checked])Yax mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf3e s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(Yimf deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiVB child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
Theorem Yimh(Choice:YU4 deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(Yimg Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(Yime call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End Qcej.
Module Qcek.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
Import QRr QHV Qcei QgB Qaz Qm5 Qfo.
 
Lemma Yimi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yax s ->w2n(YE bs)+59<=w2n tx ->
(Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->YcL bs key ->Y8m s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:Yd6 s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(YoS s bs pl rows n bo arr tx log builder msg fence first key(Yvn s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi&Fit)|((h&a&H&A&Ra&_&Ka) & (k&b&K&B&Rb&_&Kb))].
- exact(Yime s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp&os&fs&ws&P&Al&_).
unfold Yo in H,K;rewrite P in H,K;injection H as<-;injection K as<-.
destruct Slot as[T|T].
+exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(Yf3l true s hp a key Ra Al Ka)).
+exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(Yf3l true s hp b key Rb Al Kb)).
Qed.
End Qcek.
Module Q2b.
Import QU QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QkL Qar QT Qdz QbF Qan QaJ Qaj QQ Qab Qai Qcr QJ QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic Qaa QN QhQ QG Qaz QdX Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qhe Qb6 Qfo Qb3 QdB Qaq QYv QXE QcN QaR Qcu.
Import alignment.
Lemma Yimj {F}(s:state 64 F)bs tx msg fence first addr owns:Y7 s bs tx msg fence first owns ->owns addr 24 ->aligned 3 addr ->Yb6 20 owns addr.
Proof.
intros(hp&os&fs&wm&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Own Al.
destruct(Bounds addr 24 Own)as(_&_&Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j&J& ->);exists addr,24;split;[exact Own|].
unfold YB;rewrite(YnA addr 20 j Fit J).
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia.
Qed.
 
Theorem Yimk input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start(Yi guestFn_get_account)en ->reached QG.entry_call start(Yi guestFn_get_account)en ->evaluate((Yi guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycb en bs tx msg fence first key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(Al&_&X&RX&Address) (Reg&Cat)Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X Reg RX)as Both.
pose proof(Yimj en bs tx msg fence first key wide Both(or_intror Address)Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query))
(YiVF _(or_intror(or_introl eq_refl))en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)B T Arg Query) (conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(Yej mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End Q2b.
Module Qcel.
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
Import QaA Qgf QbP Qar QY QT QFQ QFt QU QTJ QbF QZ QaD QQ Qab QdB QJ Qwh Qb8g QcN Qb3q Qi5 Qae QaW Qcu.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Theorem Yiml {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yax s ->Yax t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(YyK entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yx8 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YYF commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In YvG tx_rows)by(unfold YvG,tx_rows;cbn[List.In];tauto).
apply(Ycc fin t End).
refine(Yf3v en fin bs tx msg fence first owns false YvG tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)_ ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ M Visit)T K V(proj1 Q)(proj2 Q)Exec).
refine(YMZ s en bs tx msg fence first h top owns log YJ 0(proj1 R)Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End Qcel.
Module Qcem.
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
Import QaA Qgf Qar QY QT QU QTJ QWn QbF QaD QQ Qab QdB QJ Qac Qah QCY Qcel QZi QcN QiL QKZ Qae Qbo QCI Qcu Qtn.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem Yimm {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Yax en ->commit_rows t tx fence/\reg t/\Yax t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\Yax s).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(Ycc s z E W). }
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDo s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym9 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
exact(Yiml en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])Eval W).
- pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZX en t P ret Map Run Lift Same Writers(conj Rows(conj Init Links))).
Qed.
End Qcem.
Module Qcen.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q1W QcN QaR QWY Qb3m QSn QdB QaA QbF Qar Qab QQ Qgg Qc6 QvC Qa9 QaQ Qbd QaW QJ Qaf Qaa Qao QZ QU QN QT Qae Qaq QaH Qah QdT Qam QwG QcR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Qb3I Qyd Qiw Qcl Qax QwY Qb3n Qcei.
Local Abbreviation optional_body:=(Yi guestFn_get_account_optional).
Lemma Yimn {F}(en u:state 64 F)key actual:code en=Yh ->Ya en(strlit "addr")key ->reached optional_body en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents optional_body en u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_reads_only)optional_body en site x C ltac:(first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(Yepu optional_body en key C ltac:(first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold Yepg in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcNc in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[Ym8 ?f]=>destruct(YAl x f _ _ _(YP _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YUy]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem Yimo {F}(s u:state 64 F):code s=Yh ->reached optional_body s setter u ->exists field holder tab key,(field=Qgg.Ysw \/field=block_reads) /\
YDU u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf2 YFT(fun _=>false)YIS Decl Parents optional_body s u setter
C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_set_sites_checked)optional_body s site caller C ltac:(first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycwf args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycwf args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycwf in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcNa ?f ?xs=true|- _=>rewrite(YcNc f xs H)in Enter;destruct(YAl caller f setter ls rt(YP _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
 
Theorem Yimp {F}(en:state 64 F)lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg ->
(forall(call:state 64 F)dst,Y7 call bs tx msg fence first owns ->Yax call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y8m call dst arg) ->forall site args x body ls rt r z,reached optional_body en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax call ->Yax z/\
Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qaq.YB b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbN optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yimo en call(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Yimn en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf3u call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(Yimd call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live _(YfxL call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(Yimn en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf3u call z bs tx msg fence first owns true YaF
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(Yimd call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live(or_introl Slot) (YfxL call owns dst arg Q)Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qb8e QZ QY Qad Qceg Qcei QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF.
Theorem Yimq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start optional_body en ->reached QG.entry_call start optional_body en ->evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yax call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y8m call dst key) ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(Yimc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)optional_body ltac:(vm_compute;reflexivity)Yax mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf3e s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(Yimp en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiVB child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0L input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End Qcen.
Module Qceo.
Import QY QaH Qm5 Qb8e.
Import HostMemory.
Import QU QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QkL Qar QT Qdz QbF Qan QaJ Qaj QQ Qab Qai Qcr QJ QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic Qaa QN QhQ QG Qaz QdX Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qhe Qb6 Qfo Qb3 QdB Qaq QYv QXE QcN QaR Qcu.
Import alignment.
Import QRr Qcen Qcek Qb8g QnS QaI QXe Qae QHV.
Theorem Yimr input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start(Yi guestFn_get_account_optional)en ->reached QG.entry_call start(Yi guestFn_get_account_optional)en ->evaluate((Yi guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->Ya en(strlit "addr")key ->(YcL bs key \/Ycb en bs tx msg fence first key) ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode(Reg&Cat)Links.
destruct Mode as[Sep|(Al&Low&X&RX&Address)].
- refine(Yimq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _(conj Reg Cat)Links).
intros x dst R L S;exact(Yimi x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(Yej x bs tx msg fence first _ owns R(fun p len O=>Included p len(or_introl O)))L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall(x:state 64 HostMemory.HostMemory)dst,Y7 x bs tx msg fence first wide ->Yax x ->
(Yj x tx 8=Word dst \/Yj x bs 72=Word dst) ->Y8m x dst key).
{ intros x dst R L S.
pose proof(Yvn x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yej x bs tx msg fence first _ wide R(fun p len O=>or_introl(Included p len(or_introl O))))L Gap)as Ix.
destruct(Ylf x bs tx msg fence first key(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T&B).
apply Yf3t.
destruct S as[Slot|Slot];[destruct T as(h&q&H& (_&Eq) &Live&_&Q)|destruct B as(h&q&H& (_&Eq) &Live&_&Q)];exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(Yimq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R))Arg Resolve(conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(Yej mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qceo.
Module Qcep.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
 
Import QceZ QnK Qeb QPA QO4 Qsq Qain QaH.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Lemma Yims(s t:state 64 F)key phase:mapped s ->G s ->Y96 phase s tx key ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&_&Ts&_).
pose proof(Yc3 s hp h H Ptr)as ->.
destruct(Ylk s t 8 "addr" tx(Yx item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&Dst&Key&Val&Entry&Ev&Exit).
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YKg phase s en tx key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Yc3 en h0 hw H0 P)as ->.
assert(S:Yj en tx 8=Word(Yx item))by(rewrite(f_equal(fun z=>Yj z tx 8)Entry:Yj en tx 8=Yj s tx 8);exact(proj2 Slot)).
assert(Q:Y8m en(Yx item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf3l phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(Yimd en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)ret owns
Cover Mx Live _(YfxL en owns _ key Q)Dst Key Val Ev)).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(Yf3u en fin bs tx msg fence first owns false(Build_record_table 8 20 24 32)
(Yx item)key(n2w 1)ret(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
Lemma Yimt(s t:state 64 F)key ret:mapped s ->G s ->YXU s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&Bs&_).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Bind&Dst&Key&Val&Ev).
unfold Ya in Bind,Arg;rewrite Arg in Bind;injection Bind as<-.
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YDY s en bs key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Yc3 en h0 hw H0 P)as ->.
assert(S:Yj en bs 72=Word(Yx item))by(rewrite(f_equal(fun z=>Yj z bs 72)Entry:Yj en bs 72=Yj s bs 72);exact(proj2 Slot)).
assert(Q:Y8m en(Yx item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf3l true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(Yimd en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)v owns
Cover Mx Live(or_introl S) (YfxL en owns _ key Q)Dst Key Val Ev)).
- exact(Yf3u en fin bs tx msg fence first owns true YaF(Yx item)key(n2w 1)v(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
End Marks.
End Qcep.
Module Qceq.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
 
Theorem Yimu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop)spec:
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->Yb6(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax t) /\
forall b len a,owns b len ->Qaq.YB b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(Yf3v s t bs tx msg fence first owns false spec dst key value ret(proj1 Reg)B T Links ltac:(discriminate)Member Slot M Tab K V(proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:YfxK s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h&parts&records&zones&old&fresh&index&H&_&_&Tx&Group&Strong&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ybn s tx _ _ spec Tx Member)as(xs&q&ys&Eq& (_&Field) &Width&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 s h h r q Ready(proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(Yimd s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns
Sub M Reg(or_intror(ex_intro _ spec(conj Member(conj Off Slot))))Support Tab K V Run)as(Rt&Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End Qceq.
Module Qcer.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import QceV Qceq QceZ Qdz QcN Qcu.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Theorem Yimv(s t:state 64 F)rv:let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->G s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(YimM u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeDX s t key rv M Sk Fit Run)as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YimM s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ylk u mid 40 "k" tx(Yx q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yx q)).
{ change(Yj(Yl en)tx 40=Word(Yx q));rewrite Entry;exact(proj2 Slot). }
pose proof(YimS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(Yimu en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yx q)key(n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Lookup.
End Qcer.
Module Qces.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Q98 Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Theorem Yimw input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Yimh _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))
(Qaa.Yn _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl Hi Fit(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yimv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qces.
Module Qcet.
Import Qah QeE Qar QQZ QcVt Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Qij QbVj Q37 Qo3 QY Qag Qh7 QZ Qap Qye QaD QaU QQ Qi2 Qxn Qao QJ QDt QqA QN Qdv QG Qae Qam Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QoF Qms QcW5 Qceb QceZ QcZq Qlz Qar QcN Qcu Qdz QbF Qae Qad Qac Qaq.
Import QceV Qb4C Qwh QOZ Q8e QbP Qcec QCY Qbo Q55 Qsq.
Import alignment.
 
Lemma Yimx(s x y:S):fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h&mid& [H P A L B T D E W] &K&Sx)
(q&top& [Q R Al U B1 T1 D1 E1 W1] &K1&Sy).
pose proof(Yc3 x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.
Lemma Yimy(s x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->fresh_step s x ->fresh_step s y.
Proof.
intros G D E(h&top& [H P A L B T D0 E0 W] &K&Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold Yo;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma Yimz(s:S):Reg s ->fresh_step s s.
Proof.
intros((R&_) &_).
pose proof(proj1 R)as(h&os&fs&wm&Ptr&Al&Max&_).
exists h,h;split;[constructor;auto;lia|auto].
Qed.
Lemma Yin0(s t:S):owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M((R&Links) &C)(hp&top&Frame&Keys&_).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;discriminate).
split.
- split.
+exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+exact(YtM s t bs tx msg fence first owns hp top(proj1 R)Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h&os&fs&wm&Ptr&_&_&_&Fit&Fm&Mf&Limit&_).
pose proof(Yc3 s hp h H Ptr)as ->.
refine(YMu dir tx(w2n arr+128)sel s t M C _ D B A I _).
+intros q Q;rewrite(Yc3 s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+intros b len _ _ End a(_&L);apply Keep;lia.
Qed.
End Quiet.
End Qcet.
Module Qceu.
Import QQZ Q5V Qdo.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QwN Q55 QNO Qb6 Qar Qb5 QT QU QEB Qnm Qes QaJ Qap QbV Qf1 QbK Qaj QaD QaU QVD QrR Q7x Qrs QRH Q88 QpP QG6 QQ QbS QbO Qab Qai Qcr QJ Qb8 QeI Qgl Qac Q8r Qny QcRm QcVx QhD QqA Qaa QaI QN QG Qaz Qae Qam QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas Qcet Qcec.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:YgB).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yi guestFn_ext_code_of).
Context(sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>YNK x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition Yin1:=forall en z v,reached YA sys ec en ->lower<=clock z ->Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.
Lemma Yin2 input ctxt s0 k ex ef v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys YiW ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->Index ex ->evaluate(YiW,ex)=(Some(panSem.Return v),ef) ->Layout ex ->Reg ex ->Yin1 ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Init Code.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y/\exists z,mapped z/\ Reg z/\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_&z&Mz&Rz&Step).
exact(Yin0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(Y13 ex ef v Q Mx Run _(fun x H=>proj2(proj2(proj1 H)))_ _).
- intros x y E Dom B(Bx&z&Mz&Rz&Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(Yimy z x y E Dom B Step))).
- intros x y Step(Bx&z&Mz&Rz&Prior).
split;[exact(Yi3V x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(Yimx z x y Prior Step))).
-
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiW ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3R input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypi ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdO ex en _ _ eq_refl Idx)Order eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
+exact(conj W(conj Buf(YgBZ input ctxt s0 k lower en z ec _ D U P Re Yi3S Yi3T Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+assert(Rz:Reg z).
{ refine(Code en z val(Yn _ _ _ _ _ _ Visit In)ltac:(lia)_(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)_ Body).
*exists target;exact(conj Sponge(conj Order(conj(conj(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(Yi9 ex en _ _ eq_refl Cache)(YdO ex en _ _ eq_refl Idx)))
(conj eq_refl(YCV ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
*exact(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity)Init). }
exists z;exact(conj(YQ _ _ _ _ Body Mx)(conj Rz(Yimz bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.
Lemma Yin3 input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped sys ->YH ev ->w2n rec+104<=w2n ev ->Yin1 ->forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached YA sys p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->Reg x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yh)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity)Rx)as Ren.
destruct Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Code en z rv Reach Lz Idx Len Ren Eval).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yin2 input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Idx Eval Len Ren Code).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi3U en z ex C Eval).
Qed.
End TrackCache.
End Qceu.
Module Qcev.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Q98 Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Definition Yin4(start:S)lower:=forall en z v target,Ygl start(Yi guestFn_get_account)en ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Ya en(strlit "addr")target ->Y96 true en tx target ->YXU en bs target ->G en ->G z.
Lemma Yin5 input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start(Yi guestFn_ext_code_of)ex ->lower<=clock ef ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->Y96 true ex tx target ->YXU ex bs target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->Yin4 start lower ->G ef.
Proof.
intros D start(out&Init&Path)Time Early Addr TKey BKey Run Gex Getter.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))Body ltac:(lia)eq_refl(YKg true ex en tx target eq_refl TKey)
(YDY ex en bs target eq_refl BKey)Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yimv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
Theorem Yin6 input ctxt s0 k lower sys(sel:word 64->N->Prop)cacheTag workspace kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->
(forall p len,sel p len ->owns p len) ->Yin4 start lower ->Yin1 cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start(out&Init&Path)U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time(target&Sponge&Order& (RM&Cache&Idx) &Addr&Lookup)_(Reg&Covered)Run.
assert(Origin:Ygl start(Yi guestFn_ext_code_of)ex)by(exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ Path Reach))).
pose proof(Qaa.Yn _ _ _ _ _ _ Init(Qaa.Yn _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi&Fit)|(T&B)].
+exact(Yimw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+exact(Yin5 input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel ex ef Mx Covered _ Dom Byte _ _ _).
+intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_ext_code_of)ex ef(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yi guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O Above _ q Cell.
destruct Cell as(L&H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target
D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End Qcev.
Module Qcew.
Import QaQ Qam Qfo Qgl.
Import HostMemory.
Import Qb8e QZ QY Qad Qceg Qcei QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF Qcep QceZ QO4 QPA QU2 QaI Qbh Qb6 Qn5 QML Qeb QaB QiQ Qcy QaW Qac QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation tail:=(YmT opt).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yin7 input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->Y96 true s tx key ->YXU s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out&Init&Path).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in*.
assert(Tables:Yao s bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yej s bs tx msg fence first _ owns(proj1(proj1 R)) (fun b len W=>Cover b len(or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
pose proof(Yims bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(YdcV true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(YdcS s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Block(or_introl eq_refl)Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yims bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm(cross u mark Entry Gu)(YKg false u mark tx key Entry PhaseU)AddrM MarkM)as Gz.
pose proof(YdcS mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(YDY u mark bs key Entry BlockU) (or_introl eq_refl)Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(Ypq _ _ marked last key value AtBlock(proj1 Mz)
(YDM mark marked key AddrM MarkM)Read)as[Frame|(m&z&before&done_&v&AtMark&E&K&Write&Next&_&Witness&Body&End)].
+exact(cross marked last Frame Gz).
+apply(cross done_ last End).
pose proof(Yimt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz)
(YDY marked m bs key E BlockZ)K Write)as Gm.
destruct(cross z before Next Gm)as(Reg&Links).
destruct(Y0L input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
*exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns(or_introl eq_refl)Prefix D At Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Body Cut).
*exact(YiVB _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns(or_introl eq_refl)Prefix D
At Bound ltac:(lia)U P(proj1 Reg)Body Cut Links).
Qed.
End Lookup.
End Qcew.
Module Qcex.
Import Qceo Qhe Qb6 Qee Qaz QaQ Qam Qfo Qgl.
Import HostMemory.
Import Qb8e QZ QY Qad Qceg Qcei QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF Qcep QceZ QO4 QPA QU2 QaI Qbh Qb6 Qn5 QML Qeb QaB QiQ Qcy QaW Qac QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation tail:=(YmT opt).
Import Qcev Qcew Qqq Qc5 Qfc QbI Qjh QgG QbJ Qav Qtx QCY QbP.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yin8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->w2n(YE bs)+59<=w2n tx ->forall s t ret key,Ygl start(Yi guestFn_get_account)s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key(out&Init&Path)Run Time Addr Key R.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(Yimr input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key
D U P Nib Sp Pl Floor Arr _(Yn _ _ _ _ _ _ Root Read)Get _ Room Cover Gap _ _(proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(Yca s en bs tx msg fence first key(Ya4 s en _ _ _ _ _ eq_refl)K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(Qtx.returning_empty_account_heap_frame start b u hp Map(Qav.Yae _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(YgM b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YtM b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End Qcex.
Module Qcey.
Import Qac Qae QaJ Qccq Qcec QcZq Qaq Qag Qcn QeE QdC QaD.
Import HostMemory.
Import Qav Qcef Qcej Qcek Qfo Qaz Qm5 QY Q2b Qb6 QiI Qee QwJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qar QT QU Qdz QcGE QbF Qan Qaj QQ Qab Qai QdB Qbs QJ QXE QYv QCY Qcem QZi QcGc QcN Qic QcGe QcGF Qaa QN QG QCI QbLq Q1Y QdX Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Opaque evaluate Yh guestAst.
Import QceZ Qcex QaR QbeT QSa Qhe QbS QbP.
Local Abbreviation increment:=(Yi guestFn_increment_nonce).
 
Theorem Yin9 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start increment en ->reached QG.entry_call start increment en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor(out&Init&Path)Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
Y7 en bs tx msg fence first wide/\
(Yb6 20 wide key \/YcL bs key)).
{ destruct Key as[Sep|(Al&Low&X&RX&Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both(or_introl(Yimj en bs tx msg fence first key wide Both(or_intror Address)Al)))). }
destruct Extend as(wide&Incl&Both&Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yax x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->Yl g=Yl en ->Ya g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(Yin8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover
input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path At)))Get ltac:(lia)Addr _(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(Yca en g _ _ _ _ _ _(Ya4 en g _ _ _ _ _ E)Created). }
unshelve epose proof(Yghg en t ret key Me Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz&Lz).
pose proof(YQ _ _ _ _ Get(path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(YtM z u bs tx msg fence first wide hp top(proj1 Rz)Frame Lz)].
refine(YgM z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Frame _ _);apply Keys;discriminate. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(YlU increment en _ u log(proj1 Me)ltac:(split;vm_compute;reflexivity)At Names)as J.
pose proof(Yimb input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v
D(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)A Query Cover Room J Geo(proj1 Gu)Body ltac:(lia) (proj2 Gu))as Final.
destruct(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables&Cat) &L).
exact(conj(conj(YdY t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.
Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start YA d ->reached YA d increment en ->Ybv en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->let Q:=YD5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor(out&Init&Path)Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q(Reg&Covered).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(Yn _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(Yin9 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key
D U P Nib Sponge Bl Arr Floor(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Visit)))At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL&LB&BA&AT&AF);lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YMu dir tx(w2n arr+128)sel en t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yo in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_increment_nonce)en t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros b0 len Own High End watch Cell.
destruct Geo as(BL&LB&BA&AT&AF).
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
D Root Visit U P Ms Ix Arg Key(proj1 Names)ltac:(lia)Run Time(proj1(proj1 Reg)) (Sub b0 len Own)Cell _ _ _ _);unfold YB in Cell;lia.
Qed.
End Qcey.
Module Qcez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qeb QaA Qgf QbI QaB Qar QY QT QU QOm Qb3n QbF QQ Qvd QbQT Qj0 Qac Qah Qb8g QcN QiL QiI QaR QN Qas QaQ Qbq QaW Qay Qcu.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YinA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YerI s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yax s ->Yax t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(YdZ 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(YdZ 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Ypj in Tail;subst t.
destruct(Ylk s mid 56 "addr" tx(Yx stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yx stored)).
{ change(Yj(Yl en)tx 56=Word(Yx stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(L:Yax en)by exact(Ycc s en Entry Links).
apply(Ycc fin(empty_locals mid)Exit).
exact(Yf3v en fin bs tx msg fence first wide false spec(Yx stored)key(n2w 1)value G
ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem YinB {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YhpI en bs tx msg fence first owns ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->Yax s ->Yax t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhpM en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygb s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YFN s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YerI call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(YdY call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(Ycc fin(set_locals(locals s)fin)eq_refl).
exact(YinA call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(Ycc s call eq_refl Links)).
Qed.
End Qcez.
Module Qcf0.
Import Qac Qae QaJ Qccq Qcec QcZq Qaq Qag Qcn QeE QdC QaD.
Import HostMemory.
Import Qav Qcef Qcej Qcek Qfo Qaz Qm5 QY Q2b Qb6 QiI Qee QwJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qar QT QU Qdz QcGE QbF Qan Qaj QQ Qab Qai QdB Qbs QJ QXE QYv QCY Qcem QZi QcGc QcN Qic QcGe QcGF Qaa QN QG QCI QbLq Q1Y QdX Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Opaque evaluate Yh guestAst.
Import QceZ Qcex QaR QbeT QSa Qhe QbS QbP.
Local Abbreviation increment:=(Yi guestFn_increment_nonce).
Import Qyf Qbev QeH Qar QkY QcLL QcLK QIo QcLT Qan QaJ QbS Qab Qai QJ Qb8 QcV3 QcVF Qny QhD Qaa QN QG Qaz Qeb QaA QaB Qhe Qb6 Qbeb QXe QY QT QU QQ Qac Qah QiI QzI Qaq QdC Qas QaQ Qae Qbq QaW Qcp Qay Qad.
Import Qccq ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaD QaR.
Local Opaque evaluate guestAst Yh.
Import Qccr Qcey Q4B Qcez QcG7 Qb3n QpD.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YinC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(sel:word 64->N->Prop)m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Ygl start YA d ->reached YA d Ygi s ->evaluate(YA,d)=(None,u) ->lower<=clock u ->mapped s ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Ygi,s)=(None,z) ->let Q:=YD5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr(out&Init&Path)Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q(Reg&Covered).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL&LB&BA&AT&AF).
split.
- destruct(Yi4I s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YnG s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3n input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YnG b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YnG v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YWs input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)as(_&Buf&_&_&Cap).
pose proof(@YtB HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(Yij9 a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret
Ma Cover Room(conj Ja Cap)Geo Buf ltac:(lia) (proj1 Ga)Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:YerI c bs tx msg fence first owns).
{ destruct Kc as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij c bs tx msg fence first owns X(proj1(proj1 Gc))RX)as Both.
exists ca,X;exact(conj Addr(conj Both(Yimj c bs tx msg fence first ca wide Both(or_intror Address)Al))). }
pose proof(proj1(proj2(Yhpc c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc(proj1 Gc)Key Mark)))as Rv.
pose proof(YinA c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc(proj1 Gc)Key Mark(proj2 Gc))as Lv.
pose proof(Frame v e E(conj Rv Lv))as Ge.
destruct(YWs input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)as(_&_&_&_&CapE).
apply(Frame f z F).
exact(Yin9 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca
D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Re)))
(Yn _ _ _ _ _ _ Root Re)Room Cover Arg(or_intror Ke) (conj Je CapE)Geo ltac:(lia)
(proj1 Ge)Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel s z M Covered _ Dom Byte _ _ _).
+intros h H.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YVC Ygi s z(w2n hp)_(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
+refine(Yar(strlit "bal_accounts")Yhr _(Ygi,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Ygi,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J ltac:(lia)Cm Cell K Kind Sp Pre(proj1(proj1 Reg)) (Sub b len Own)W _ _ _ _);unfold YB in W;lia.
Qed.
End Qcf0.
Module Qcf1.
Import Qan Qae QaA QbF Qcf0 Qcec Qlz QceZ Qdz QwJ QdX QiI QaR Qdo QuE.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe Qyf Qbf2 QKS QeH Qar QY Qgw QU QcLK QIo QcLc QyZ QaJ QZ Qap Qaj QaD QrR Quu QQ QcOZ Qab Qai QAn QJ Qb8 Qac QPn QcRE QcRF QDe Q8i QcXq QcOa Qny QDh QhD QvA Qaa QN QkC QG QNi Qaz Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YinD sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Ygl start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->evaluate(YhV,w)=(Some(Exception(strlit "EvmErr")ex),last) ->let Q:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(Yn _ _ _ _ _ _ Init Route)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YVj w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4f w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4g msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(YnG w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&ByteLast&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(YnB _ _ _ _ w s Frame Covered)).
pose proof(YinC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room z last(YQ _ _ _ _ Pre Ms)Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End Qcf1.
Module Qcf2.
Import QceZ Qcec Qlz Qab QuE Qdo.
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
Import Qij QT Qag Qe5 Qf5 Qcc QZ QbD Qap QaF QaD QbG QaU QQ QdG QJ Qac Qny QhD QvA QqA QoF QN QbAF QlO QxC Qae.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(YD5 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma YinE(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq(G&Reads);split.
- exact(YtB bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(YnB _ _ _ _ x y Eq Reads).
Qed.
Lemma YinF(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YinE z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YtI st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(YinE u before Res).
exact(YimW bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys(fun a Bound=>Words a ltac:(lia)) (YinE z st Hst(Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(YinE last t End).
refine(YimX bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last
_(conj G(conj D(conj Byte Low)))Prev).
change(mapped(Yl before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YQ _ _ _ _ B Men).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YQ _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YQ _ _ _ _ B Men).
Qed.
End Start.
End Qcf2.
Module Qcf3.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs QcZq Qmj Qcec Qar QaA Qsq.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YinG(s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first(owns:word 64->N->Prop)packet bytes hp top sel:mapped s ->(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->Yo s hp ->YD5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YD5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0(((Runtime&Cat) &Links) &C0)End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0&old&fresh&warm&Layout).
pose proof(Yc3 s hp h0 Ptr0(proj1 Layout))as ->.
change(YGt s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:Ygq s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YIi s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_&_&_&_&TF&FM&Top&FH&_);intros;apply Mem;lia. }
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(YieQ s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(Yidr s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;pose proof(Span b len P)as(_&L&Hi).
unfold YB in C;apply Low;lia.
- exact(YiPr s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
- refine(YMu dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YB in Cell;lia.
Qed.
End Qcf3.
Module Qcf4.
Import Qcf3 Qcec Qij QeE QbP QcN QaA QuE Qdo.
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
Import QFa QbeK QxN QI1 QbmU Qar Qcs Qag Qci Qav QcR Qan Qap QaF Qaj Qco QaD QfX QQ QgI QRP QdG Qaf Qao QJ Qbu QhD QqA Qaa QN QdC QG QkT QuE Qdo.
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
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar Qe0 QT Qag Qci QcR QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma YinH input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->Reg x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
refine(YinG x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key YqC ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yar _ _ Cl(Yi guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run));apply All;cbn;tauto.
+refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yi guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma YinI input ctxt s0 k(p:S)child ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
destruct(YYn x y(strlit "run_precompile")args Yhh ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:Ygg en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:Yhm Yhh=true)by(vm_compute;reflexivity).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Yhh,en)Hit Pure _ _ Run(YZt r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)prologue p _ _ Cp eq_refl Visit));exact World. }
refine(YinG x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(YgzE input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia)Below Run Flow). }
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key YqC ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yar _ _ Cl(Yhh,en)C B _ _ Run));apply All;cbn;tauto.
+refine(Yar(strlit "bal_accounts")Yhr _(Yhh,en)C _ _ _ Run);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yhh,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End Qcf4.
Module Qcf5.
Import QuE Qdo.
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
Import alignment.
Import Parameters.
Import QmH QCV QLP QIy QSP QY QT Qd2 Qb0 Qes Qan QaJ QZ Qap QbU QbV Qf1 QbK QaD QaU Qgv Qbn QpP QQ QjI QbO Qab Qai Qcr Qao QJ Qbu Qac Qah Qny QcXe QhD QvA Qk7 QN QG Qd3 QkJ Qae Qau Qad Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas QDt QOZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
 
Section Registered.
Context(cacheTag:YgB)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->Yln x y ->G x ->G y).
Local Abbreviation Q:=(YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Ypo h x ev).
Definition YinJ(x:S):=exists y,mapped y/\Yln y x/\G y.
Lemma YinK x:mapped x ->G x ->YinJ x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.
Lemma YinL x:YinJ x ->G x.
Proof. intros(y&M&O&H);exact(Keep y x M O H). Qed.
Lemma YinM x z:Yln x z ->YinJ x ->YinJ z.
Proof.
intros(A&B&C&D)(y&M& (E&F&J&W) &H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.
Lemma YinN f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz h ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad h ev ->Y8 h ->Layout h ->G h ->
(forall site f args,Ydx Yh4 f=true ->YN site f args ->forall x p ls rt rv z,reached(YdM(Yi f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->Q z/\G z) ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiYz h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\YinJ x).
assert(Move:forall x y,Ypa x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yyv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(YinM x y Heap Snap). }
assert(Inv:((YkD h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (YinL _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YQ _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(YinK z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(YinK h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(YinL _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qcf5.
Module Qcf6.
Import Qcf4 Qcf5 QOZ Qcf3 Qcec Qij QeE QbP QcN QaA QuE Qdo.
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
Import QFa QbeK QxN QI1 QbmU Qar Qcs Qag Qci Qav QcR Qan Qap QaF Qaj Qco QaD QfX QQ QgI QRP QdG Qaf Qao QJ Qbu QhD QqA Qaa QN QdC QG QkT QuE Qdo.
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
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar Qe0 QT Qag Qci QcR QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YinO input ctxt s0 k(p z:S)child floor lower r ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->Reg p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Reg t) ->Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yeh YGw prologue=true)by(vm_compute;reflexivity).
set(Tracked:=YinJ Reg).
assert(Data:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(YinM Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(YinL Reg(YimX bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z(Yux prologue p Tracked Data YGw _ Mp _ Check p r z(reached_root _ _)(YinK Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(YinK Reg y(YQ _ _ _ _ Body Mx)_).
destruct(Y3D f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(YinI bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At(Force x Prev)Enter Body Good).
- assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YinH bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(Force(set_locals ls(dec_clock x)) (Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body).
Qed.
End Effects.
End Qcf6.
Module Qcf7.
Import Qcef Qcej Qcek Qfo Qaz Qm5 QY Q2b Qb6 QiI Qee QwJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qar QT QU Qdz QcGE QbF Qan Qaj QQ Qab Qai QdB Qbs QJ QXE QYv QCY Qcem QZi QcGc QcN Qic QcGe QcGF Qaa QN QG QCI QbLq Q1Y QdX Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Opaque evaluate Yh guestAst.
Theorem YinP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->(Yb6 20 owns sender \/YcL bs sender) ->(Yb6 20 owns recipient \/YcL bs recipient) ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym9 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result)))
(Yhqn en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)Yax lower ret _ Me Links Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(YtM x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg Held.
+assert(O:Ygl start getter u).
{ destruct Origin as(o&V&Earlier);exists o;exact(conj V(Yn _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,Ya u(strlit "addr")key/\(Yb6 20 owns key \/YcL bs key)).
{ destruct(YRG en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
assert(End:reg v/\Yax v).
{ destruct Operand as[Query|Sep].
- exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub(ex_intro _ key(conj Addr Query))
(YiVF _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Query)Reg Held).
- refine(Yimg _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(Yimi call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(Yej call bs tx msg fence first _ owns Rc(fun p len H=>Sub p len(or_introl H)))Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+assert(Key:exists key,Ya u(strlit "addr")key/\(Yb6 20 owns key \/YcL bs key)).
{ destruct(YNd en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
destruct(Yimb input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
D(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)Addr Operand Sub Room(J _ u At)Geo Reg Body Time Held)as(End&L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.
Lemma YinQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->(Yb6 20 owns recipient \/YcL bs recipient) ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al&Low&X&RX&Address)].
- exact(YinP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient(or_intror Sep)QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(Yimj en bs tx msg fence first sender wide Both(or_intror Address)Al)as Query.
assert(Other:Yb6 20 wide recipient \/YcL bs recipient).
{ destruct QR as[(Fit&Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(YinP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient(or_introl Query)Other Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(YdY t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem YinR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->Ycv bs tx msg fence first en recipient ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al&Low&X&RX&Address)].
- exact(YinQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_intror Sep)Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(Yimj en bs tx msg fence first recipient wide Both(or_intror Address)Al)as Query.
destruct(YinQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient QS(or_introl Query)Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(YdY t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem YinS input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Ygl start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Ybt en log ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->reg t/\Yax t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(YinR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_introl QR)Names Geo Gap Init Run Cut Links).
Qed.
End Qcf7.
Module Qcf8.
Import Qcf7 QccL QCd QOZ Qan QxJ QS1 Qcex Q98 Qaz Qhe Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas QVL Qdo.
Import asm.
Import Qdo QuE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QD4 QPB Qb6 QKp QgK QeH Qar QY QT Qag Qav QcR QaJ Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 QhD QvA QN7 Qaa QaR QN Qaq QdC QG Qaz Qbv QmR QJj.
Open Scope N_scope.
Import Qm1 Qla Qas.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
 
Theorem YinT buf cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop)input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=YD5 bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ygl start prologue en ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n anchor+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Step t.
Proof.
intros builder Step D start U P Pro(out&Out&Origin)Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop0& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(YgW en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(YgW en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Gm:Step m).
{ refine(YimX block pl rows n bo arr tx j buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel(Cover _ _(or_intror(conj eq_refl eq_refl)))Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg&Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by now rewrite G.
split.
- exact(YinR input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(Yn _ _ _ _ _ _ Origin Move)))At Room Cover Sender Recipient Sy Ry(conj Jm Cm)Bounds ltac:(lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YMu dir tx(w2n arr+128)sel m t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yo in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_move_ether)m t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At(proj1(proj1 Reg)) (Sub base len Own)Cell ltac:(lia)ltac:(lia)ltac:(unfold YB in Cell;lia)Initial U P Run Time ltac:(lia)Sender Recipient Sy Ry Order ltac:(now rewrite G)Before BeforeTx Jm Cm)as(_&_&Keep).
exact Keep.
Qed.
End Qcf8.
Module Qcf9.
Import Qcf5 Q0H QPD Qx7 Qbp QuE Qdo.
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
Import alignment.
Import Parameters.
Import QmH QCV QLP QIy QSP QY QT Qd2 Qb0 Qes Qan QaJ QZ Qap QbU QbV Qf1 QbK QaD QaU Qgv Qbn QpP QQ QjI QbO Qab Qai Qcr Qao QJ Qbu Qac Qah Qny QcXe QhD QvA Qk7 QN QG Qd3 QkJ Qae Qau Qad Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas QDt QOZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh guestAst.
 
Section Registered.
Context(cacheTag:YgB)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->Yln x y ->G x ->G y).
Local Abbreviation Q:=(YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Ypo h x ev).
Lemma YinU f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz h ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad h ev ->Y8 h ->Layout h ->G h ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->QPD.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb0(Yi f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->Q z/\G z) ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiYz h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\YinJ G x).
assert(Move:forall x y,Ypa x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yyv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(YinM G x y Heap Snap). }
assert(Inv:((YkD h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(YgZb h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (YinL G Keep _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YQ _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(YinK G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(YinK G h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(YinL G Keep _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qcf9.
Module QcfA.
Import Qcf9 QPD Qbp Qx7 Q7o Q3h Qax Qdo.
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
Import alignment.
Import Parameters.
Import QT Qkh Qes Qan QaJ QbU QbV Qf1 QbK QaD QaU QQ QbS QjI QbO Qab Qai Qcr Qao QJ Qac Q8e QDt QhD Qk7 Qaa QG Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas Qcf5 Qcec Qbn Qb0 QpP Qap QN QY.
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YinV(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->mapped start ->lower<=clock t ->(op=241 \/op=242) ->evaluate(Yi f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yaz h ev rec ->Yad h ev ->Y8 h ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->QPD.sender_site site=true) ->reached(before_mark Yb0(Yi f0))h site x ->YN site f args ->reached YA s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YinU cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _(reached_root(Yi f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yi f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(YimY bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (Yn _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply Ymj in W;cbn[Yh4 List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here(Yn _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcfA.
Module QcfB.
Import Qdo.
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
Import alignment.
Import Parameters.
Import QT Qkh Qes Qan QaJ QbU QbV Qf1 QbK QaD QaU QQ QbS QjI QbO Qab Qai Qcr Qao QJ Qac Q8e QDt QhD Qk7 Qaa QG Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas Qcf5 Qcec Qbn Qb0 QpP Qap QN QY.
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YinW(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->mapped start ->lower<=clock t ->(op=244 \/op=250) ->evaluate(Yi f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yaz h ev rec ->Yad h ev ->Y8 h ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YUP cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(YdM(Yi f0))h site x ->YN site f args ->reached YA s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YinN cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgQ Yhd _ _ _ _ _ _ _ _(reached_root(Yi f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yi f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ymj in Name;cbn[Yh4 List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(YimY bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (Yn _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(Yn _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcfB.
Module QcfC.
Import Qar Qsq QhF Qfh Qae QcZq QccN QceX QkO Qlz QceZ QcN Qcu QbNK Qce Qsi QGC QbXl Qb9k QeE Qag QbP QbF Qap.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRQ Qb5 QY QT Qpg QU Q8d QPi QcLt Qb0 Qcx QaJ QZ Qap QaF QaU Qsi Qk3 QQ QjI QbRP Qab Qbl Qao QJ Qac Qb9 Qk7 QaI Ql9 QN Qaq Qas QAs Qam QEs QbmJ QPe QiK Qau Qc1N QTS Qcbi QaR Qb6 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QbdD QceW QbN7 Qcec QccZ QaI Qcp QSw Q2P QaA Qaq QiI.
Import lemmas.
Section Warm.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma YinX(x z:S)ev rec args p ls rt r:let builder:=BuilderKeyBuffer buf in
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,sel b len ->owns b len) ->mapped x ->YH ev ->YfV x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YFh(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow((Reg&Links0) &Rx).
destruct Rel0 as(addr&Key&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y y z ex(proj1 Mx)Run). }
pose proof(YnU x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(WQ:YfyP a hp addr).
{ destruct Rel as(h&P&K).
pose proof(Yc3 y hp h Hp P)as E;subst h.
destruct(YgeY y hp ev a b Rows')as(Tab&Ord&Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_&_&_&_&_&_&_&End&_).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj Reg(conj Links0(YOA x dir _ _ sel owns Incl Rx))))as Init.
destruct(YgS3 y z ev a addr v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A&B&_).
exact(conj(conj A B)(YnB _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A&B&C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx))|exact(eq_trans(f_equal(@memaddrs 64 _)Start)(proj2 Mx))]. }
assert(Slot:Yj entry msg 152=Word(Yx a))by(rewrite<-S152;exact(f_equal(fun x=>Yj x msg 152)Start)).
assert(He:Yo entry hp)by(unfold Yo;rewrite(f_equal(@globals 64 _)Start:globals entry=globals y);exact Hp).
pose proof(YhF y entry hp a(f_equal(@memory 64 _)Start) (f_equal(@memaddrs 64 _)Start) (f_equal(@be 64 _)Start)Row)as Re.
pose proof(YimN entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
a hp addr _ ret Bs Tx Fence Me A B C(or_introl Slot)Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)_).
destruct(YfyQ entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence
Me(proj1 A) (or_introl Slot)Re He WQ T K V SetCall)as(_&W&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel y z Mx(YnB _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf8P(Yi guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yi guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros q len O _ _ u Cell.
rewrite(f_equal(@memory 64 _)End:memory z=memory fin), (W q len u(Incl q len O)Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End QcfC.
Module QcfD.
Import Qd3 QcfA QkL Q3h Qxo Qee Qb6 QPD Qar Qx7 Qb5 QY QT Qkh Qax Qes Qan QaJ QZ QbU QAU QbV Qbp Qf1 QbK QaD QaU Qrs QRH QpP QQ QbS QjI QbO Qab Q0I QVk Q7o Qai Qao QJ Qbu Qac Qah Q8e Q7F Q9p Q4T QDt QhD Qaa QaI QN QG Qae QPe QiK Qau Qad Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YinY input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 h ->Y8 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->reached(YeC op)h site x ->YN site f args ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->Yb8 x z bs tx msg fence first/\Layout z/\G z) ->forall pre result,evaluate(YeC op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(YRh input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YinV cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(Yep s h ev rec(f_equal(@Yy _)Eq)Ex) (Yem s h ev(f_equal(@Yy _)Eq)Buf)Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZi s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(YinX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiZ4 cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:Ydx Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try(left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiYs x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Yb8 x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yqf h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YQV f W Ne Nw).
- intro Kind.
refine(Y3f input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QcfD.
Module QcfE.
Import QaQ Qam Qfo Qgl.
Import HostMemory.
Import Qb8e QZ QY Qad Qceg Qcei QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3Q QaA Qar QT QU Qb3n QbF Qan Qaj QaU QQ Qb3R Qab Qai QdB Qao QJ Qwh QcVe Q1W QcN Qic Qaa QaR QN QG Qbo QdX Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Import QcGE QcGF Qcep QceZ QO4 QPA QU2 QaI Qbh Qb6 Qn5 QML Qeb QaB QiQ Qcy QaW Qac QbS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Local Abbreviation tail:=(YmT opt).
Import Qcev Qcew Qqq Qc5 Qfc QbI Qjh QgG QbJ Qav Qtx QCY QbP.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem YinZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->Yin4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key(out&Init&Path)Run Time Addr Phase Block R.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ refine(Yin7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _(YKg true s en tx key eq_refl Phase)(YDY s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(Qtx.returning_empty_account_heap_frame start b u hp Map(Qav.Yae _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(YgM b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YtM b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End QcfE.
Module QcfF.
Import Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yina input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad h ev ->Y8 h ->Y8 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->G z) ->forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Yid op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y7F input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YinW cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(Yep s h ev rec(f_equal(@Yy _)Eq)Ex)Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiZ8 s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(YinX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiZ4 cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydx Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiLB input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Yb8 x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yqf h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YiZC cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(YdM(Yi f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(Y9S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QcfF.
Module QcfG.
Import QcfD Q9S Q9R Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QbcS QTS QbYD QHu QbRQ Qpg QcLs QYF Q8d QPi QcLt Qb0 Qap QcMC QE1 QbRP Qcr QbF2 QcXf QcRj QcRo Qk7 QAs QEs QbRO Qd3 QcfA QkL Q3h Qxo Qee Qb6 QPD Qar Qx7 Qb5 QY QT Qkh Qax Qes Qan QaJ QZ QbU QAU QbV Qbp Qf1 QbK QaD QaU Qrs QRH QpP QQ QbS QjI QbO Qab Q0I QVk Q7o Qai Qao QJ Qbu Qac Qah Q8e Q7F Q9p Q4T QDt QhD Qaa QaI QN QG Qae QPe QiK Qau Qad Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yinb input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 h ->Y8 s ->
(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->reached(YeC op)h site x ->YN site f args ->reached YA s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->G z) ->forall pre result,evaluate(YeC op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out&O&Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(YinY cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(YiZB cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind))as(R&Q&_).
refine(conj R(conj Q _)).
refine(Yin3 cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz(Index Kind)).
refine(Yin6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YinZ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
- assert(Cases:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+destruct(YiZp cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
+pose proof(YRh input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YiZo cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End QcfG.
Module QcfH.
Import Qan QxJ QS1 Qcex Q98 Qaz Qhe Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas QVL Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qhe Qxo QHV Qee Qb6 QPD Qar Qx7 Qb5 QT Qnm Qb0 QaJ Qap QaF Qf1 QbK Qaj QaD QgB QaU Qrs Qsi QQ Qs4 Qn5 Qab Q0I Q7W QZd Qai Qao QJ Qb8 Qac Qo6 QWO Q9F QhD QnS Qaa QaI QN QG Qam QiK Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yinc input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeC op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G(Reg&Covered).
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Regions).
destruct(Ysb a u e x z Yb0 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5j op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix(YKy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a x addr Regions Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Ken:Ycv bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(Yca x en bs tx msg fence first key(Ya4 x en _ _ _ _ _ eq_refl)K). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+refine(Yin8 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Lz(proj1 Lay)key(Ywn bs tx msg fence first en key Ken(proj2(proj2 Ien)))Arg Ien owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel en z Mx(YnB _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfaC en z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros b len O L _ addr Cell;apply Frozen;split;[unfold YB in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QcfH.
Module QcfI.
Import Qah Qcu QaI QccO QbTn Qce Qms Qap Qac Qaq Qceo QcZq Qlz QceZ Qdz QcN QaA QbF Qcn QeE Qag QbP Qae Qm5 Qawr QwJ QdX Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt QbXn QbTk QiA Qar QT QU Qan QaJ QZ Qaj QaD QgB QQ QbS QbO Qab Qai Qao QJ Qb8 Qo6 QSr Qaa QN SiteTracker QG Qad.
Import QcX7 Qcbv QhD QvA QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yind input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->YH ev ->Ya5 en ev rec ->G en ->R en ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X
D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post&Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(Yimr input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Origin At)))
(Yn _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(YgJp input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec
D M0(Yn _ _ _ _ _ _ Sys At) (proj1 I)Kp eq_refl Fr(Yh7 en x ev rec eq_refl Stack)U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(Yh7 y z ev rec(eq_trans(f_equal(@Yy _)Same)Data)Sy)].
apply(YnB _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YMu dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yo x h)in H0;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yo;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yar(Yag false)Yhr _(Yi guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);apply Keep;split;[unfold YB in Cell;lia|exists base,len;auto].
Qed.
Theorem Yine input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya5 x ev rec ->C z/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yind input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit)Out Nib Sp Pl Bounds Gap Room Sub Fr(Yh7 x y ev rec eq_refl Stack)
(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(YnB _ _ _ _ x y eq_refl Covered)
(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End QcfI.
Module QcfJ.
Import QcfI Qfo Qce QpP Qan QxJ QS1 Qcex Q98 Qaz Qhe Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas QVL Qdo.
Import asm.
Import QVL Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h Qxo Qb6 Qar Qx7 Qb5 QT Qpg Qkh Qnm QPi Qb0 QaJ QZ Qap QAU Qf1 QaD QaU Quu Qrs Qsi QQ QbS Qab Q7V Qai Qaf Qao QJ Qb8 Qac Qah QcXP QcX7 Qny QhD Qaa QN QG Qam QPe QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yinf input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeC 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->rjbL x ev rec x ->
(forall b len,sel b len ->X b len) ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G(Reg&Covered).
destruct(Ysb a u e x fin Yb0 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:Yjc inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(Y6L bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))as(Rt&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
split;[exact(Yej inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _(conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(Yind input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia)Room Cover Fe(Yh7 x inner ev rec eq_refl(proj1(proj1(proj1 Bx))))Re(YnB _ _ _ _ x inner eq_refl Covered)Small Run)as(_&Post&Read&_).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QcfJ.
Module QcfK.
Import QcfG QcfH QcfJ QcfD Q9S Q9R Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QbcS QTS QbYD QHu QbRQ Qpg QcLs QYF Q8d QPi QcLt Qb0 Qap QcMC QE1 QbRP Qcr QbF2 QcXf QcRj QcRo Qk7 QAs QEs QbRO Qd3 QcfA QkL Q3h Qxo Qee Qb6 QPD Qar Qx7 Qb5 QY QT Qkh Qax Qes Qan QaJ QZ QbU QAU QbV Qbp Qf1 QbK QaD QaU Qrs QRH QpP QQ QbS QjI QbO Qab Q0I QVk Q7o Qai Qao QJ Qbu Qac Qah Q8e Q7F Q9p Q4T QDt QhD Qaa QaI QN QG Qae QPe QiK Qau Qad Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Ying input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 h ->Y8 s ->
(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->
(forall b len,sel b len ->X b len) ->forall pre result,evaluate(YeC op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out&O&Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YJ<=w2n tx)by lia.
refine(Yinb cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+exact(Yinc input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel
D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here
x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+pose proof(YRh input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(Yinf cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End QcfK.
Module QcfL.
Import Qab Qcec Qbxa QbmH QY Qce Qdo QuE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qbdp Qbdr QTF QbbE Q7E QbXy QbY4 Qx7 QT Qfa Qb0 QaJ Qap Qbp QaF Q0E QaD QaU Qbn QpP QaN QQ QbS Qai Qcr QJ Qac Qah Qny QhD Qaa QN QG Qks Qau Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yinh input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre) ->
(forall pre u en mid val,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->
(exists target,caller_path Yb0 target u(Yi f0)h) ->Yy pre=Yy u ->r=Some(panSem.Return val) ->reached(Yi f0)h Ybo en ->YF en ev ->Yy en=Yy u ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YEx u en ->rjbL h ev rec pre ->Layout pre ->Reg mid/\Ycl mid) ->Reg t/\Ycl t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->YrS pre t ev ->Reg t/\Ycl t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(Ykg pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:YkD pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhJw pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys(Ygym pre t Path)Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygg2 h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t(YQ _ _ _ _ Early Mh)LiveP L(YYE t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(YrS pre t ev))as[Tail|No].
{ destruct(Reject pre(YQ _ _ _ _ Run Mh)LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yi f0)h Ybo en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybo,en))as[res z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(YggH f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post&child&cr&F&Floor&Fit&Stack).
split.
- refine(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YQ _ _ _ _ Call(path_mapped _ _ _ _ Mh Reach))_ Post).
exact(conj(f_equal(@globals 64 _)Back)(conj(f_equal(@memaddrs 64 _)Back)(conj(f_equal(@be 64 _)Back)
(fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(Yh7 mid t child cr(f_equal(@Yy _)Back)Stack)))).
Qed.
End Loss.
End TrackCache.
End QcfL.
Module QcfM.
Import Qcu QdC QgB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo Qee Qb5 QT Qb0 Qan QaJ Qap Qf1 QbK Qaj Qrs QQ Qab QZd QcP3 Qai QJ Qac QbfI Qaa QaI QN QG QiK Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yini input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->Yax pre ->Ybv pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjQ h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YiEW input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Time bs tx Bs Ts)as(Order&Linked&_).
assert(Tables:Ybv pre bs pl rows n bo arr tx log builder msg fence first)by exact(conj R(conj Reads(conj Order Linked))).
destruct(YKy 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QcfM.
Module QcfN.
Import Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yinj input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad h ev ->Y8 h ->Y8 s ->
(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YJ<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(Yina cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(Yin3 cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(Yin6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YinZ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
Qed.
End TrackCache.
End QcfN.
Module QcfO.
Import Qby Qaa.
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
Import Qbcu QPy Q5T Qbcq Qbd5 QY QT Qa2 Qb0 Qcx QcZ QZ QbD Qap QaF QV7 QtM QBt QQ QiZ Qgp Qo1 Qab Qj4 QJ Qac Qah QEb QiW Qkl QN Qks QQ1 Qau QbV QbO Qi1 Qh5 Qa8 Qbd6 Qbd7 QaP QIe QQF QoD QbW0 QPB Qx9 Qc7 Qag Qbo Qbg Qae Qxv QjW QjA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd8 QOq QbFG Qce QbG Qcr QdZ QG.
Lemma Yink input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->message_site s t ev rec ->Ycl t.
Proof.
intros D Root Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)
(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(At:reached QG.entry_call(set_clock k s0) (Yi guestFn_frame_start)entry)by exact(Yn _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya5 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YfBP opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:YiC entry(Yaa(memory entry)child 112)).
{ pose proof(Ybp entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite<-E.
exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(Yh7 final t child cr Final(Yfbr input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End QcfO.
Module QcfP.
Import QcfO Qcf3 Qcec Qcr QaA Qar QEP Qag QeE QbP Qao QfX Qcs Qav QuE Qdo.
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
Import alignment.
Import Parameters.
Import Qbd8 Qbcu Q5T QbmG Qbe1 QbmQ QT Qb0 Qan Qap Qbg QbV Qf1 Qaj QaD QpP QQ QbO Qbk Qab Qpa QJ Qah QhD QqA Qk7 Qaa QN QG Qks Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yinl input ctxt s0 k op(h pre en mid:S)ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi(YaA op))h ->
(op=244 \/op=250) ->evaluate(YdM(Yi(YaA op)),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi(YaA op))h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->YoH en ev rec ->YaM en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->w2n YG<=w2n ws ->w2n bs<=w2n arr+128 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Ydu cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->let Reg:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
Reg pre ->Reg mid/\Ycl mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y8 en).
{ unfold Y8,YaK;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
pose proof(Ygdk en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgeO en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyl en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(Yink input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
assert(Range:Ygg en).
{ destruct Aen as(p&fp&sp& (H&_) &B&L&_&_&_&A&_).
exists p;exact(conj H(conj B(conj L A))). }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)
(Ybo,en)At eq_refl _ _ Launch Logic.I(N.le_0_l _)Range)as(stop&Hz&_&Lim&Al).
pose proof(Yggm en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygz4 input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_&item&ad&inner& (Placed&Cache0) &_).
destruct(Yla pre ws bs item(proj1 Cache0)Placed)as(_&Bound).
refine(YinG pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel(YQ _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Sub Low Htop Init Hz Al(conj Growth Lim)_ Dom Byte _).
- intros name[<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+refine(Yar(strlit "bal_accounts")Yhr _(Ybo,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Ybo,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End QcfP.
Module QcfQ.
Import Qcec Qbxa QbmH QY Qce QuE Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QTF QbbE QbXy QbXx QbY4 QT Qfa Qb0 QaJ Qap QaF QEr Q0E QaD QbG QaU Q8y Qbn QpP QaN QQ QbS QjI Qab Qai Qcr Qpa QJ Qac Qah Qny QhD Qk7 Qaa QN QG Qks Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yinm input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\Yj pre ev 88=Yj h ev 88) ->
(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->Yj pre ev 88=Yj h ev 88 ->
(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Reg mid/\Ycl mid) ->Reg t/\Ycl t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->YrS pre t ev ->Reg t/\Ycl t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(Ykg pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:YkD pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhJw pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys(Ygym pre t Path)Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP(conj Pin Rpre)Log(ex_intro _ _ eq_refl) (One eq_refl))as(Post&child&cr&F&Floor&Fit&Stack).
pose proof(One eq_refl)as Final.
split.
- refine(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YQ _ _ _ _ E(path_mapped _ _ _ _ Mh R))_ Post).
exact(conj(f_equal(@globals 64 _)Final)(conj(f_equal(@memaddrs 64 _)Final)(conj(f_equal(@be 64 _)Final)
(fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(Yh7 mid t child cr(f_equal(@Yy _)Final)Stack)))). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre(YQ _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgSh h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP& (Pin&Rpre) &Log);exact(Reject t(YQ _ _ _ _ Early Mh)LiveP(conj Pin Rpre)(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre(YQ _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgSn h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QcfQ.
Module QcfR.
Import QceU Qce Qcf1 QdC QjX Qee QcLT Qan Qae QaA QbF Qcf0 Qcec Qlz QceZ Qdz QwJ QdX QiI QaR Qdo QuE.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf2 QKS QcLK QcLc QyZ QrR Quu QcOZ QcRE QcRF Q8i QcXq QcOa Qyf QOy QRd QPh QOz QQT Qty QeH QY Qgw Qag Qc7 QU QIo Qci QcR QbD Qap QAZ Qaf QAn QPn QDe QRy QRB QDh QkC QNi QaW Qcf2 Qcf6 Qcf8 QceT QEP Qbcu QbfQ Qb6 QCd QxN QFa QI1 QbfZ QbfT QjA Qan QZ QbG QaV Qah Qny QRz QcXy QRA QRs QvA QqA QOZ QcfK QcfL QcfM Qbp Qx7 Qhe Qxo QNW QNr Qee Qar Qkg Qb5 QT Qes QaJ Qbg QbV QaF Qf1 QbK QaD QaU Qrs QQ QbS QbO Qab Qai Qcr QJ Qac QPZ QvE QDt QO5 QhD Qaa QaI Qm3 QN QdC QG Qks Qae Qbf QiK Qau Qad Q5T QcfN QcfP QcfQ Qh5 Qi1 Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QoF QiZ QbfS.
Local Example YdF9:forallb(fun key=>forallb(Qag.entry_ok key Yd3Y)(functions guestAst) &&Qag.keeps_key key Yd3Y(Yi guestFn_frame_open))(strlit "ws"::YiF)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yinn sel ws kb input ctxt s0 k lower(a u z last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop)m v ca sender(sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->Ygl start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->w2n YG<=w2n ws ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->let Q:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
reached YA a YfK z ->YXd z ev rec m(n2w 2) ->YiZ z(strlit "csnap"::YfI) ->Y8 z ->qbb e ev rec z ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->Yj z m 32=panSem.Word ca ->Ycb z bs tx msg fence first ca ->Yj z m 16=panSem.Word sender ->Ycv bs tx msg fence first z sender ->w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->Q z ->evaluate(YfK,z)=(Some(panSem.Return v),last) ->Q last/\Ycl last.
Proof.
intros D boot builder base U P Nib Sp Pl(o&Out&Origin)DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q
Reach(_&Ez&Cz&Cm&Kind)Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(Yn _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YeX z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiL0 YA a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YnG z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(YeO z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At DRun Call)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbD _ _ _ _ At);symmetry;exact(YbD _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Keys:forall key,List.In key(strlit "ws"::YiF) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YdF9 key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Entry(or_introl eq_refl))as Em.
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:Ya5 entry child cr).
{ refine(YimL op opened entry ev rec m child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)_ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold YF;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(Yh7 final last child cr End(YimJ input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP final last(YQ _ _ _ _ Call Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(YinF bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out
Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(Ya6 _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(Yn _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP z p Mz(eq_trans(f_equal(@memaddrs 64 _)Eq)De) (eq_trans(f_equal(@be 64 _)Eq)Be0)_ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key(or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Yla a ws bs item(proj1 Cache)Placed)as(_&Limit).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z(strlit "ws")D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:YF p child)by(change(YF(Yl p)child);now rewrite Eq).
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(YinO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned RoomP input ctxt s0 k p y child(cr+n2w 103)%w lower r ws
D Visit Ap Fc ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(Y0f input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call)Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(YinT buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m
bs pl rows n bo arr tx log msg fence first sender ca D U P Visit(ex_intro _ o(conj Out(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc(eq_trans(Cells _ _)Link)
(Yel entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ Eq)SenderEntry)
(YgW entry p _ _ _ _ _ ca(Ya4 entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End QcfR.
Module QcfS.
Import Qah Qcr Qce QcfR Qcf1 QdC QjX Qee QcLT Qan Qae QaA QbF Qcf0 Qcec Qlz QceZ Qdz QwJ QdX QiI QaR Qdo QuE.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe Qyf Qbf2 QKS QeH Qar QY Qgw QU QcLK QIo QcLc QyZ QaJ QZ Qap Qaj QaD QrR Quu QQ QcOZ Qab Qai QAn QJ Qb8 Qac QPn QcRE QcRF QDe Q8i QcXq QcOa Qny QDh QhD QvA Qaa QN QkC QG QNi Qaz Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yino sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Ygl start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->evaluate(YhV,w)=(None,mid) ->let Q:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->exists child z last rv ca sender(sp:word 64),reached YA a YfK z/\
YXd z ev rec child(n2w 2) /\YiZ z(strlit "csnap"::YfI) /\
Y8 z/\qbb e ev rec z/\Ybv z bs pl rows n bo arr tx log builder msg fence first/\
Yj z child 32=panSem.Word ca/\Ycb z bs tx msg fence first ca/\
Yj z child 16=panSem.Word sender/\Ycv bs tx msg fence first z sender/\
w2n child+176<=w2n sp/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\
Q z/\evaluate(YfK,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(Yn _ _ _ _ _ _ Init Route)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDW w mid ev rec(proj1 Mw)(proj2(YiAh w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDX w s msg Frame Seed Launch)as Start.
destruct(YVj s bs pl rows n bo arr tx log builder msg fence first Start(Yfp w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4b s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4c input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(Yg6 e w s ev rec Frame Bank)Pre))as Iz.
destruct(YiAi bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeX s ev rec(proj1(proj1(Yg6 e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(YnB _ _ _ _ w s Frame Covered)).
pose proof(YinC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_&_&_&L&_).
unfold Ya in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj(YXH input ctxt s0 k lower _ a z D U P Root Visit Time)
(conj Iz(conj Tz(conj _(conj Kz(conj _(conj _(conj Room(conj _(conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.
Lemma registered_stack_frame(x y:S):Yl y=Yl x ->Ycl x ->Ycl y.
Proof.
intros E(ev&rec&Fr&Lo&Hi&St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(Yh7 x y ev rec(f_equal(@Yy _)E)St)))).
Qed.
Lemma Yinp sel ws kb input ctxt s0 k lower(a u w mid e:S)v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n YG<=w2n ws ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ygl start YA a ->reached YA a YhV w ->evaluate(YA,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->let Q:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->YvB w msg ->evaluate(YhV,w)=(v,mid) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Q mid/\(v=None ->Ycl mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL&LB&BA&_);lia).
destruct Cases as[->|[err ->]].
- destruct(Yino sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)as(child&z&last&rv&ca&sender&sp&Visit&Bind&Keys&Arena&Bank&Tables&To&Key&From&Read&Space&Ptr&Qz&Call&Exit).
destruct(Yinn cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp
D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R&C) &Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R)
(YnB _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(YinD cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End QcfS.
Module QcfT.
Import Qdo QuE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiX Qei Qbe QxN Qar QyR Qe0 QT Qom Qa2 QU Q9f Qap QaL QaG QbU Q0E QaD QUH QEe Qbn QpQ QbNL QjX QrR Qyw QQ QqJ Qhy Qab Q4s Qao Qbu Qah Q8i QcRJ QcRL QcOQ QhD QvA QqA Qkx QhC QN SiteTracker QEL Qae Qam Qay Qad.
Open Scope N_scope.
Import Qm1 Qla Qas QDe Qcf5 QoF QOZ.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Current:=(Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Let FullState:=fun x=>Current x/\YinJ Reg x.
Lemma Yinq(x:S):FullState x ->Current x/\Reg x.
Proof.
intros(L&y&M& (G&D&B&Low) &R).
exact(conj L(Older y x M D B ltac:(intros;now rewrite G)Low R)).
Qed.
Lemma Yinr(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::YjD) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->FullState x ->qbb o ev rec z ->FullState z.
Proof.
intros Fr Gap G D B Keep(L&Del)Iz.
split;[exact(YiU1 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After x z Fr Gap G D B Keep L Iz)|].
refine(YinM Reg x z(conj G(conj D(conj B _)))Del).
intros q H;apply Keep;intros i I;apply Yqj;[exact Fr|cbn[YjD List.In]in I;intuition lia|lia].
Qed.
Lemma Yins(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->FullState x ->FullState z.
Proof.
intros Fr Gap E D B L.
exact(Yinr x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Ypi o x z ev rec E(proj1(proj1(proj1 L))))).
Qed.
Lemma Yint(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Yvv[64;72;184]dst val=true ->FullState x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->FullState z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof(YfzV x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(Yinr x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In YjD]in In|-*;tauto.
Qed.
Lemma Yinu(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->FullState x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->FullState z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfzU x z o ev rec r Mx Fe Gap(proj1(proj1(proj1 L)))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDO HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbE _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(Yinr x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[YjD List.In]in I|-*;tauto.
Qed.
Lemma Yinv root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcF root h FullState site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::YjD) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[YjD List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfzT root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(Yinr x z Fr Gap(YfZe c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGH c z ev _ YbNz r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(YfzF root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YfZd Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(Yinr x z Fr Gap(YfZf c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGH c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma Yinw root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcH f=true ->YN site f args ->YcF root h FullState site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Live Enter Run Flow.
destruct(Yinq x Live)as(L&G).
split;[exact(YiU6 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YinK Reg z(YQ _ _ _ _ Run Mx)(Older x z Mx D B _ Low G)).
intros k I;apply Keys;apply in_or_app;now right.
Qed.
Lemma Yinx(s t:S)stmt r writers:Yj9 YKv(YFs writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Current s ->Reg s ->
(forall site f args,writers f=true ->YN site f args ->Yhn stmt s(fun x=>Current x/\Reg x)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Current t/\Reg t.
Proof.
intros Check M Fe Gap Init Seed Writers Run Flow.
apply Yinq.
pose proof(fun x z=>Yins x z Fe Gap)as T.
refine(YEt stmt s FullState(fun p=>YKv p||arithmetic_read_only(arithmetic_reader 5)p)
(YEP(YFs writers))M(fun x z _=>T x z)_ _ Check r t(conj Init(YinK Reg s M Seed))Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YKv in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZV in Rc;subst q.
exact(Yinu x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(Yint x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args CheckFn Here.
apply orb_true_iff in CheckFn as[Ar|CheckFn].
{ apply Ytu;exact(reader_invocation stmt s FullState f Ar T M site args Here). }
unfold YFs in CheckFn;rewrite !orb_true_iff in CheckFn.
destruct CheckFn as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytu.
exact(Yinw stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s FullState _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytu.
exact(Yinv stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytu.
exact(Yinv stmt s site f args M Fe Gap(or_intror Credit)Here).
+intros x p ls rt rv z Route L Enter Body Fl.
destruct(Writers site f args Wr Here x p ls rt rv z Route(Yinq x L)Enter Body Fl)as(Post&Next).
exact(conj Post(YinK Reg z(YQ _ _ _ _ Body(path_mapped _ _ _ _ M(Yac _ _ _ _ Route)))Next)).
Qed.
End LocalWrite.
End TrackCache.
End QcfT.
Module QcfU.
Import QcfT QoF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qee Qcf QsL QjF QyR Qkd Q9f Qan QaJ Qap Qbp QaD QaU QCF Qbn QaN QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qah QcOR QDe QcVA QcOQ QhC QN QG QR9.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Live:=(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\Reg x).
Lemma Yiny(x y:S):mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Live x ->Live y.
Proof.
intros M Fr Gap E D B(State&Held).
split;[exact(YiU2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x y Fr Gap E D B State)|].
refine(Older x y M D B _ _ Held).
- intros key _;now rewrite(f_equal snd E:globals y=globals x).
- intros q _;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yinz(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yj9 YKv(YFs arm)yes=true ->
(forall u,reached YbF en yes u ->forall site f args,arm f=true ->YN site f args ->Yhn yes u Live site f args) ->reached YbF en p s ->evaluate(p,s)=(r,t) ->Yaf r ->Live t \/exists m last,reached YbF en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbF en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDJ _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(Yiny pre u Mp Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(Yinx cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Reg Older u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap(proj1 Iu) (proj2 Iu) (ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(Yiny last t(YQ _ _ _ _ Bind(path_mapped _ _ _ _ M Site))Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End QcfU.
Module QcfV.
Import Qan QxJ QS1 Qcex Q98 Qaz Qhe Qcej Qcer QceV QceZ QcN Qcu QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas QcfT QcVA Qdz QwJ QbF Qdo QcV4 QVL QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QbW4 QZc QHV Qbfb Qee Qar QT Qkd Q9f QcMc Qnm Qan QaJ QbD Qap Qbp QaF Qaj QaD QgB Qbn Qsi QQ Qa6 Qs4 Qn5 Qab QBm Qai Qao QJ Qb8 QcOR QDe Q8i QWO QcPT Qny QhC QnS Qaa QN SiteTracker QG Qam.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma Yio0 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YN site(strlit "get_account")args ->Yhn(before_mark gc_m1 YbF)h(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order(out&Init&Origin)Nib Sp Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiU9 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
Decl Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(_&_&_&Index&_).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8R h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysb a u h x z gc_m1 YbF site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yis x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylu bs tx msg fence first h c addr(YuG h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yin8 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower Decl U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv addr _ Body Lz Addr Kc Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Origin Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywn bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YMu dir tx(w2n arr+128)chosen c z Mx(YnB _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h0 H.
pose proof(proj1(proj1 Re))as(hh&os&fs&wm&PtrZ&_&Max&_).
unfold Yo in PtrZ,H;rewrite PtrZ in H;injection H as<-.
destruct(YfaC c z(w2n hh)rv(proj1 Mx) (ex_intro _ hh(conj PtrZ(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ watch CellZ;apply Frozen;split;[unfold YB in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
Lemma Yio1 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->G h ->evaluate(before_mark gc_m1 YbF,h)=(r,t) ->YaX r ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t/\G t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub G L Gh Run Flow.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
refine(Yinx cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)h t _ r YZc(proj1 YiD6)M Fr Gap L Gh _ Run Flow).
intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(Yio0 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns chosen
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub Here).
Qed.
End TrackCache.
End QcfV.
Module QcfW.
Import Qan QcXi Qcey Qcec QwJ QdX QbF QaA QceZ Qdz Qlz QcXh Qdo QuE.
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
Import HostMemory.
Import extra.
Import QbI QZc Qhe Qyf Qee Qb6 QeH Qar QT QU Qkd Q6I QEJ QcMn QyZ QcMe Qlx QaJ Qap Qbp QaD QaU Qsi QQ QbS Qfb Qab Qai Qao QJ Qb8 Qac QcNX QcV3 QcRT QDe QcVE QcOg Qny QcOh QhC Qaa QN QdC SiteTracker QG Qaz.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yio2 sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcT/\root=before_mark Ysu YcT) ->reached YbF en branch h ->Ybt a log ->
(exists child,YH4 h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->Yhn root h(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap Under Nib Sp Pl Bounds Room Cover Sub G branch h root Kind At(Journal&Cap) (child&Packet)site args Here x p ls rt r z Route(State&Reg&Covered)Enter Body Fl.
split;[exact(YiZH cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNA x site _ args p ls rt Here Enter)).
- exact(proj2(Ysb a u h x z Ysu YcT site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8t h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKn x child bs pl rows n bo arr tx log builder msg fence first(YiAk h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QZc.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjE(Yi guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qee.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(Qb6.Ya4 x c _ _ _ _ _ eq_refl)Created)).
assert(Jc:Ybt c log).
{ split;[exact J|].
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj2 journal_globals_fixed));exact Cap. }
destruct Bounds as(BL&LB&BA&AT&AF).
exact(covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns c z rv sender a chosen
D U P Nib Sp Pl ltac:(lia)ltac:(lia)Under Visit Tc Sub Room Cover Addr Kc Jc(conj BL(conj LB(conj BA(conj AT AF))))High Body Time(conj(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)
(YnB _ _ _ _ x c eq_refl Covered))).
Qed.
End TrackCache.
End QcfW.
Module QcfX.
Import Qar Qsq QhF Qfh Qae QcZq QccN QceX QkO Qlz QceZ QcN Qcu QbNK Qce Qsi QGC QbXl Qb9k QeE Qag QbP QbF Qap QceW QbN7 Qcec QcVC Qaq Qdo QcV4 QVL QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaA QbI QU7 Qhe Qxl Qb6 Qblo QbN9 QEP Qar QY QT QU Qkd QcLl QcLk QcLm Qlx Qap Qbp QaD QgB Quu Qsi QQ QgH QSw Qbl Qj0 Qao Qac Qbgg QDe QcRI QcRH Qny QhD QhC Qjq QN Qaq Qas SiteTracker QaQ Qae Qcp.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yio3 sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->YjQ s msg 152 ->Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
YN site(strlit "warm_address")args ->Yhn(before_mark gc_m2 YgO)s(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Bs Tx Fence Incl G Here x p ls rt r z Route(Live& (Reg&Links) &Covered)Enter Body Fl.
split;[exact(YiUE cacheTag sel ws kb a e o s ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QU7.YnY).
{ change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeQJ _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2y(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKS s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(proj1 Idx)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(row&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4y s t ev(Yx row)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&value&Entry&ExitFin&Names&Tab&Key&V&SetCall).
pose proof(Yfp s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Idx)as(Rm&Cache&IdxE).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx row))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhF s en hp row(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4w en bs tx msg fence first ca hp row Ce SlotE H(proj1 Re))as Query.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns s en Entry(conj Reg(conj Links(YOA s dir _ _ chosen owns Incl Covered))))as(A&B&C).
pose proof(YimN en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
row hp ca _ value Bs Tx Fence Me A B C(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as Post.
assert(End:Yl z=Yl fin)by exact(eq_trans(eq_sym Exit)ExitFin).
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)(YnB _ _ _ _ fin z End _)).
destruct(YfyQ en fin bs tx msg fence first row hp ca _ value owns Bs Tx Fence
Me(proj1 A) (or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as(_&W&_&top&Pt&Grow).
destruct(evaluate_invariants _ _ _ _ SetCall)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)chosen en fin Me(YnB _ _ _ _ s en Entry Covered)_ Dom Byte _ _ _).
- intros h Ph;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;exists top;auto.
- refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- refine(Yar(Yag false)Yhr _(Yi guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- intros b len O _ _ addr Cell;exact(W b len addr(Incl b len O)Cell).
Qed.
End TrackCache.
End QcfX.
Module QcfY.
Import QcVD QcV9 Qdo QQZ QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbI Qbe QU7 Qhe Qb6 Qbbl Qar QT QU Qkd Q9f QcLn QcMe QcLl QcLm Qnm Qlx Qan QaJ Qap Qbp Qaj QaD QgB QaU Quu Qsi QQ QbS Qab Qai Qj0 Qao QJ Qb8 Qac QcRO QcRG QDe QcVB QcVC Qo6 QSr Qny QhC Qjq Qaa QN QkC SiteTracker QG.
Open Scope N_scope.
Import Qm1 Qla Qas Qah Qcu QaI QccO QbTn Qce Qms Qap Qac Qaq Qceo QcZq Qlz QceZ Qdz QcN QaA QbF Qcn QeE Qag QbP Qae Qm5 Qawr QwJ QdX Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt QbXn QbTk QiA Qar QT QU Qan QaJ QZ Qaj QaD QgB QQ QbS QbO Qab Qai Qao QJ Qb8 Qo6 QSr Qaa QN SiteTracker QG Qad.
Import QcX7 Qcbv QhD QvA QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcd0 Qhe Qb6 Qcec.
Theorem Yio4 input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target(X:word 64->N->Prop)cell dir floor packet(stop:word 64)(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,X b len ->owns b len) ->G en ->R en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->G z/\R z.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Incl Reg Rx Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof Bounds as(BL&JB&BA&AT&AF).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(Yimr input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Origin At)))
(Yn _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_intror(Yca en x _ _ _ _ _ _(Ya4 en x _ _ _ _ _ eq_refl)Mode)) (proj1 Gx)(proj2 Gx)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- apply(YnB _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YMu dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yo x h)in H0;unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yo;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yar(Yag false)Yhr _(Yi guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);refine(created_alive_word input ctxt s0 k sys en z ret lower bs pl rows n bo arr tx log buf msg fence first target owns watch
D Sys Visit U P Time Sponge Ix Addr Mode(proj1(proj1 Reg))_ Whole).
split;[unfold YB in Cell;lia|exists base,len;exact(conj(Incl base len Own)Cell)].
Qed.
Section TrackCache.
Context(cacheTag:YgB).
Lemma Yio5 sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YN site(strlit "is_account_alive")args ->Yhn(before_mark gc_m2 YgO)s(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiUG cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgF _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfp w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(Yio4 input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns
D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia)Room Cover Sub(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg)
(YnB _ _ _ _ w en eq_refl Covered)Body).
Qed.
End TrackCache.
End QcfY.
Module QcfZ.
Import Qaz Qb6 Qaq QaR QcVE Qcd1 QXE QYv QiI Q2b QcZq QceZ Qdz QcN QaA QbF Qcn QeE Qag QbP Qae Qlz QwJ QdX Qcec QVL QuE Qdo QcV7.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbI QbbZ QbZc QU7 Qhe Qbbv Qb6 Qar QT QU Qkd QcLw QcM3 QcLn QcMe QcLl QcLm Qlx Qan Qcx QaJ Qap QS1 Qbp QaF Qaj QaD QgB QaU Quu Qsi QQ QbS Qa6 Qfb Qab Qai Qbl Qj0 Qaf Qao QJ Qb8 Qac QcV8 QcRP QcRS QDe QcVD QWO QcPT Qny QhD Qby QhC Qfc QnS Qjq Qaa QN QkC SiteTracker QG.
Import QdD Qcz QRL.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yio6 sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)s(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub Extra Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiUJ cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgaC,YgaG in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4y s w ev(Yaa(memory s)ev 168)ca M K0 Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YWB en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKh input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5f ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKi q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeX x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
*destruct Under as(out&Init&Path).
destruct Cx as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yij en bs tx msg fence first owns X(proj1(proj1 Re))RX)as Both.
pose proof(Yimj en bs tx msg fence first ca wide Both(or_intror Address)Al)as Query.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct(YiVE _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide en z rv
D U P Nib Sp0 Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Rp)))V Body Lz Room(fun b len H=>or_introl(Cover b len H)) (ex_intro _ ca(conj Addr Query))
(YiVF _(or_introl eq_refl)en lower bs tx msg fence first wide ca Mx
ltac:(left;apply Cover;left;left;left;left;auto)ltac:(left;apply Cover;left;left;right;auto)Addr Query)
(conj Both(proj2(proj1 Re))) (proj2 Re))as((Tables&Cat) &Links).
exact(conj(conj(YdY z bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)Links).
*destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)chosen en z Mx(YnB _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
-- intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yhw(Yi guestFn_account_deployable)en z(w2n hp)_(proj1 Mx)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
-- refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- refine(Yar(Yag false)Yhr _(Yi guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- intros b0 len O High _ watch Cell.
destruct Bounds as(BL&LB&BA&AT&AF).
refine(deploy_word owns watch YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(proj1(proj1 Re))_).
split;[unfold YB in Cell;lia|exists b0,len;exact(conj(Sub b0 len O)Cell)].
Qed.
End TrackCache.
End QcfZ.
Module Qcfa.
Import Qan QcOR Qbn Qah QcfU QcfT QcfV QcfW QcfX QcfY QcfZ Qcec Qdz QwJ QdX QbF QaA QcVB Q9f QoF QcXh Qdo QuE.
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
Import HostMemory.
Import extra.
Import QbI QZc Qhe Qyf Qee Qb6 QeH Qar QT QU Qkd Q6I QEJ QcMn QyZ QcMe Qlx QaJ Qap Qbp QaD QaU Qsi QQ QbS Qfb Qab Qai Qao QJ Qb8 Qac QcNX QcV3 QcRT QDe QcVE QcOg Qny QcOh QhC Qaa QN QdC SiteTracker QG Qaz.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem Yio7 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Ybt a log ->G en ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbF,en)=(r,t) ->Yaf r ->let Q:=fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in
Q t \/exists m last,reached YbF en YcT m/\Q m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last/\
(exists child,YH4 m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->Yhn(before_mark Ysu YcT)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5Y en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbF en YgO w ->YiDo msg a w ev).
{ intros w At;exact(proj2(YiDq input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbF en branch h ->(branch=gc_col \/branch=YcT) ->exists child,YH4 h child msg).
{ intros branch h At Kind;refine(YiDn msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDp msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
pose proof(Yio2 cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D Work High Before After U P Site R Body Low M Fr Gap Under Nib Front Pl Bounds Room Cover Sub)as Nonce.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiD6 as(_&Short&Reads&Inc).
pose proof(Yinz cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older en)as Stage.
destruct(Stage _ _ _ _ _ en t r(fun _=>false)M Fr Gap C1(fun y v=>Yio1 cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first y v cell dir floor packet stop owns chosen
D Work Before After U P Site R Body Low M Fr Gap Target Floor Order Under Nib Front Pl Bounds High Room Cover Sub Init Held)Short ltac:(intros x _ site f args Bad;discriminate Bad)(reached_root _ _)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
pose proof(proj2(Yi8X input ctxt s0 k lower a u en m ev bs tx msg fence first
D U P Site R Body Low M Sender Visit)ca Arg Key Link)as ReadSeed.
pose proof(path_mapped _ _ _ _ M Visit)as Mm.
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgO,m)=(v,y) ->YaX v ->Q y).
{ intros y v.
refine(Yinx cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older m y _ v YND
Reads Mm Fr Gap(proj1 Im) (proj2 Im)_).
intros site f args Name Here.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct ReadSeed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&L&T&K&C&_).
exact(Yio3 cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(w2n stop-w2n packet)owns chosen
Before After Mm Fr Gap L T K C ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)ltac:(apply Cover;left;right;auto)Sub Here).
- apply bool_decide_spec in A;subst f.
exact(Yio5 cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site(Yn _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here).
- apply bool_decide_spec in B;subst f.
exact(Yio6 cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site(Yn _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here). }
destruct(Stage _ _ _ _ _ m last r YPs M Fr Gap C2 Prefix Inc
ltac:(intros x A site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f;exact(Nonce gc_col x gc_col(or_introl(conj eq_refl eq_refl))A Journal(Contract _ _ A(or_introl eq_refl))site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Tail&Final)].
- left;exact(Yiny cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older
last t(YQ _ _ _ _ Rest Mm)Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)
(f_equal memaddrs Exit)(f_equal be Exit)Done).
- pose proof(Contract _ _ Hit(or_intror eq_refl))as Facts.
right;exists y,z;refine(conj Hit(conj Iy(conj Tail(conj(eq_trans Exit Final)(conj Facts _))))).
exact(Nonce YcT y _(or_intror(conj eq_refl eq_refl))Hit Journal Facts).
Qed.
End TrackCache.
End Qcfa.
Module Qcfb.
Import QcXj Qcfa QcfU QcfT Qcec Qdz QwJ QdX QbF QaA Qan QoF Qdv QbP QcXh Qdo QuE.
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
Import HostMemory.
Import extra.
Import Qhe QNO Qcf QsL Qar QAB QjF Qkg QkU Qqi QT QU Qkd Q9f Q6I QyZ QcLW Qkh Qav Qlx QaJ Qap Qbp Qaj QaD QaU QCF Qbn QaN QQ Qfb Qab Qai QfZ Qao QJ Qb8 Qac Qah QcRV QDe QcXi QcOU Qny QhC Qaa QN QkC SiteTracker QG Qaz QR9 QnT.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ysu YcT).
Lemma Yio8 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a body h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->owns packet bytes ->w2n msg+176<=w2n packet ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
Yhn(before_mark mark body)h(fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here Owned Room G x p ls rt r z Route(State&Reg)Enter Body Fl.
split;[exact(YiZJ cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args
D Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywm _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdO1 start a YA lower site' x args Map(Qav.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJt(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YWj(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeX x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YQy(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
refine(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room x z(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R'))Dom Byte _ Keep Reg).
intros key I;rewrite Gm,FLOOKUP_UPDATE;vm_compute in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
Qed.
Theorem Yio9 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJF a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjQ en msg 152 ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Ybt a log ->G en ->Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(YbF,en)=(r,t) ->Yaf r ->let Q:=fun x=>Yrk cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in
Q t \/exists h z w last v,reached YbF en YcT h/\Q h/\Yl t=Yl z/\
evaluate(YcT,h)=(r,z) /\reached YcT h YhV w/\Q w/\
evaluate(YhV,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start builder Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(Yio7 cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub Journal Held Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Q pre).
{ intros pre v Prefix Good.
refine(Yinx cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older h pre _ v YS4
YiDG Mh Fr Gap(proj1 Bank) (proj2 Bank)_ Prefix Good).
intros site f args Name Here;unfold YS4,YPs in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(Yio8 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysu YcT site args cell dir floor packet(w2n stop-w2n packet)owns chosen
D Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here Owned Room). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ysu(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w YcT h/\
reached YbF en(Seq YhV(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhV(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDJ _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(Yiny cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older z t(YQ _ _ _ _ Rest Mh)Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(Yiny cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older pre w(YQ _ _ _ _ Exec Mh)Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDH w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End Qcfb.
Module Qcfc.
Import QaA QbP QuE Qdo QVL.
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
Import alist.
Import extra.
Import QkL Qbcb QCV QSa QbcI QbcH QbcD QIy QcM6 Qan Qap QbK QaD Qcd QQ Qab QhD QqA QN Qae Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas Qcf3 Qcec Qcf5 QOZ Qev Qar QaI Qac QJ QN.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Context(cell dir packet:word 64)(floor bytes:N)(owns chosen:word 64->N->Prop).
Let Reg:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen.
Definition YioA(x:S):=
(((YkD e x ev ev ev ev ev ev rec watch/\
(Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot e x bs tx/\YinJ Reg x)) /\
Yad x ev/\Y8 x) /\record_words e x rec).
 
Lemma YioB second early:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->w2n rec<=w2n watch ->mapped e ->Yb5 e Yc9 Yc8 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y3Q(creation_cut early second)e(YioA).
Proof.
intros Sub Low Level M Layout Floor Fe Gap Front Before After.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Snap&Del) &Buf&Ga) &Words).
destruct(Ygav x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YKH cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:QkL.YeT e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:Qdo.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ych e x z bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
assert(Next:Reg z).
{ destruct Del as(y&My& (Gy&Dy&By&Wy) &Init).
destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YinG y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp _ chosen
My Sub Low _ Init T Al Span _ _ _ _).
- unfold Yo in*;now rewrite<-Gy.
- intros key A;rewrite<-Gy;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- now rewrite Dom,Dy.
- now rewrite Byte,By.
- intros q Lo End;rewrite Keep,Wy;try reflexivity;change(w2n Yz)with scratchStart in Span;lia. }
pose proof(YQ _ _ _ _ Run Me)as Mz.
refine(conj(conj(conj(conj Empty Cz)(conj Iz(conj Sz(YinK Reg z Mz Next))))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(Ygck e en second _ M Layout(Ygbl early second e en f args Visit))as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbx x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End Qcfc.
Module Qcfd.
Import QuE Qdo QVL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QHs QbbE QbcD Qee QSP Qar QcM9 Qkh Qav Qd2 Qes Qan QaJ Qap QbK Qaj QaD QaU Qgv QbEM Qcd QYH Qbn Quu Qrs QpP QQ Qa6 QbO Qab Qai Qao QJ Qb8 Qac Qah Q8e QcR8 QcXl QcXk Qny QDt QcR7 QhD QvA Qaa QN QG Qt7 Qau Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcXm Qcfc Qcec Qcf5 QQ.
Lemma YioC sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes(owns chosen:word 64->N->Prop):owns packet bytes ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->YioA cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YioA cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen z.
Proof.
intros Owned Room Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
set(Reg:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen).
pose proof(YinL Reg(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room)x Del)as Live.
destruct(YiYz x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:YeT x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YimY bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room cacheTag start x z x ev rec ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as(_&Next).
assert(Empty:YeT e x ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(expand_create_bundle cacheTag sel ws kb start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf
Before After Cs Root Here Mx Fr Gap Clear(conj(conj(conj(conj Empty Cell)(conj Bundle Snap))(conj Buf Ga))Words)Enter Body Fl)as(((Watch&Pin&Step) &Placed) &Rec).
exact(conj(conj(conj Watch(conj Pin(conj Step(YinK Reg z(YQ _ _ _ _ Body Mx)(Next Live)))))Placed)Rec).
Qed.
End TrackCache.
End Qcfd.
Module Qcfe.
Import Qan QxJ QS1 Qcex Q98 Qaz Qhe Qcej Qcer QceV QceZ Qdz QcN Qcu QwJ QbF QaA QdX Qces Qceu Qcec Qcca Qcbi QcZq Qlz Qla QRH QaJ Qf1 Qae QhD Qaq Qag QeE QbP Qcn QaR Qas QVL Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qhe Qxo QHV Qee Qb6 QPD Qar Qx7 Qb5 QT Qnm Qb0 QaJ Qap QaF Qf1 QbK Qaj QaD QgB QaU Qrs Qsi QQ Qs4 Qn5 Qab Q0I Q7W QZd Qai Qao QJ Qb8 Qac Qo6 QWO Q9F QhD QnS Qaa QaI QN QG Qam QiK Qau.
Open Scope N_scope.
Import Qm1 Qla Qas Qjh QkL QHs QHV Qee Qar QY QT QcM0 QcLz QcM5 QcM9 Qnm Qan QaJ QZ Qap Qaj QaD QgB QYH QpP Qsi QQ Qa6 Qs4 Qn5 Qab QVS Q6i Qai Qao QJ Qbu Qb8 QcXk QWO QcPT Qny QnS Qaa QN QkC QG Qam.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcXl Qcfc Qcf5 Qdz.
Lemma YioD X q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi guestFn_op_create)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YN site(strlit "get_account")args ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
YcF(creation_prefix false)e(YioA cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At((( (Watch&Cell) &Seed&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(YiZN cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args
D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words)Enter Body Fl)as(((WatchZ&Pin&Step) &Placed) &Rec).
destruct(YinL G(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel Owned Room)x Del)as(Reg&Covered).
destruct Scan as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6I start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5r start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yis x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(YQ _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(YinK G z Mz _))))Placed)Rec).
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yin8 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(Ywn bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YMu dir tx(w2n arr+128)sel c z Mx(YnB _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfaC c z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold YB in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End Qcfe.
Module Qcff.
Import QuE Qdo QVL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QHs QbbE QbcD Qee QSP Qar QcM9 Qkh Qav Qd2 Qes Qan QaJ Qap QbK Qaj QaD QaU Qgv QbEM Qcd QYH Qbn Quu Qrs QpP QQ Qa6 QbO Qab Qai Qao QJ Qb8 Qac Qah Q8e QcR8 QcXl QcXk Qny QDt QcR7 QhD QvA Qaa QN QG Qt7 Qau Qa5.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qcfc Qcfd Qcfe Qcf5 Qcec Qdz QwJ QdX QbF QaA Qaz.
Lemma YioE X ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->forall q,Yex ev rec q ->YeF ev rec q ->cellP e ev rec q(memory e q) ->YioA cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A&B&L&_);lia).
set(Layout:=fun x:S=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdo.account_snapshot e x bs tx/\YinJ G x).
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap&Del);split.
- exact(Yyv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- split;[|exact(YinM G x z(proj1 D0)Del)].
destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ych e x z bs tx Snap(Y1Z cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(Ygbm e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YioB cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YioC cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet(w2n stop-w2n packet)owns sel Owned Room
Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YioD cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:YeT e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(Yjd e bs tx)(YinK G e M Reg))))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.
Lemma YioF sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->Ydu cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdo.account_snapshot a pre bs tx/\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfp a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfP bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(Ykg e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa5.Yds in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YioE sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap&Del) &_) &_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(Ych a e pre bs tx(YdX a a e bs tx Ea(Yjd a bs tx))Snap).
- exact(YinL G(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)pre Del).
Qed.
End TrackCache.
End Qcff.
Module Qcfg.
Import QcfS QcOW Qcr Qb0 Qt2 QkC Qcfb Qcff Qcec QceZ Qlz Qdz QwJ QdX QbF QaA Qbxa QbmH Qdo QuE.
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
Import HostMemory.
Import extra.
Import Q0m Qhe QBp QKS Qee QIy QNO Qar QY QU Qkd QcMZ Q6I QWN QyZ Qes Qlx Qan QaJ QbK Qaj QEr QaD QaU Qgv QRl Qbn QrR Quu Qrs QQ QbO Qab Qai Qce QJ Qb8 Qac Qah QcOm QcRB QDe QcXj Q8i QcXm QwO Qny QDh QcR3 QhD QeN Qaa QN QG Qaz Qt7 Qau.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YioG sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YE bs)+64<=w2n log ->Ybt a log ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yl e=Yl a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->YIJ d e ev rec ->evaluate(Yfj d,e)=(r,t) ->Yaf r ->
(forall en,reached(Yfj d)e YbF en ->YJF a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjQ en msg 152) ->Ygl start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->let Reg:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Reg e ->Reg t/\Ycl t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender
Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_&_&Setup).
assert(Shift:forall x y,Yl y=Yl x ->Reg x ->Reg y).
{ intros x y Eq(R&C).
exact(conj(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R)
(YnB _ _ _ _ x y Eq C)). }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YioF cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,Yaz x ev rec ->Ycl x).
{ intros x St;destruct(YeX x ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
{ intros ex E0.
destruct(YiDT input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low
Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|((val&H) &_)].
- exact(Place t St).
- congruence. }
pose proof(YiKC root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YPv e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St&_) &_) &_);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXS d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YN3 a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfp pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(Yim a pre en _ _ _ _ _ _ Pass(Yon pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre&Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(YdX a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(YbF,en)=(rr,mid) ->Yaf rr ->Reg mid/\
(Yaz mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\Ycl mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ysp a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(Yg6 e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(Yio9 cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal(Shift pre en Eq Gpre) (conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:Yqp rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiE1 input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1(proj1 Live)))))Call Rest F)as Launch.
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(Yinp cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sp Pl Front Bundle Under(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))Body Low(proj1 Journal)Bounds High Sub Room Cover Fr Gap(proj1 Iw) (proj2 Iw)Launch Test ChildCase)as(Done&Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H&Ret)|(_&Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+exact(conj(Shift mid t Back(proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWN.frame_set_var mid _ val _).
enough(Reg w/\Ycl w)as(Rw&Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid&Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E&Sw)|(ex&E)]].
*assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(Yep mid post ev rec(f_equal(@Yy _)F)St)as(Stack&Bank&Record).
split;[|exact(Place w(YZo _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
Stack Tail Go)as Refund.
destruct(YhJw post w Refund)as(Dom&Byte&Keys).
exact(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room post w Mp Dom Byte Keys(Ygym post w Refund)Gpost).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q post w _ Hs Tail)as(ret& ->).
assert(Ew:Yl w=Yl post)by(rewrite(QEr.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w(eq_trans Ew F)Sw)).
*discriminate E.
Qed.
End TrackCache.
End Qcfg.
Module Qcfh.
Import Qcf2 Qcf6 Qcf8 QceT QEP Qbcu QbfQ Qb6 QCd QxN QFa QI1 QbfZ QbfT QjA Qan QZ QbG QaV Qah Qny QRz QcXy QRA QRs QvA QqA QOZ QcfK QcfL QcfM Qbp Qx7 Qhe Qxo QNW QNr Qee Qar Qkg Qb5 QT Qes QaJ Qbg QbV QaF Qf1 QbK QaD QaU Qrs QQ QbS QbO Qab Qai Qcr QJ Qac QPZ QvE QDt QO5 QhD Qaa QaI Qm3 QN QdC QG Qks Qae Qbf QiK Qau Qad Q5T QcfN QcfP QcfQ Qh5 Qi1 Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YioH input ctxt s0 k lower(s en t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n ws ->YH ev ->w2n rec+104<=w2n ev ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
let builder:=BuilderKeyBuffer buf in
reached YA s Ybo en ->lower<=clock t ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->YYw en en bs tx msg fence first ->YgzZ en t rec ->Yaz en ev rec ->Y8 en ->YoH en ev rec ->Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t/\Ycl t.
Proof.
intros bytes D start(o&Out&Path)Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(Yn _ _ _ _ _ _ Path Main)as Origin.
pose proof(Yn _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(Ybo,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(YimK input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between(Ygdj false en t ev rec(proj1 Me)Arena Parent Sep Stack Between Logic.I Launch)_).
destruct Rows as(from0&to0&H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(Dt&_&Bt&_).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t(YQ _ _ _ _ Run Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(YinF bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkE en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)as(_&Te&Je&sender&recipient&From&To&A&C).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(YimW bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me(eq_trans(f_equal(@memaddrs 64 _)E)Di) (eq_trans(f_equal(@be 64 _)E)Bi)_ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Yla en ws bs item(proj1 Cache)Placed)as(_&Bound).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(YinO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned Room input ctxt s0 k p z child(cr+n2w 103)%w lower r ws
D Visit Act Fr ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(YinT buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm
bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit(ex_intro _ o(conj Out(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr(eq_trans(Cells _ _)Ptr)
(Yel entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)
(YgW entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)).
Qed.
End TrackCache.
End Qcfh.
Module Qcfi.
Import QOZ QcfK QcfL QcfM Qbp Qx7 Qhe Qxo QNW QNr Qee Qar Qkg Qb5 QT Qes QaJ Qbg QbV QaF Qf1 QbK QaD QaU Qrs QQ QbS QbO Qab Qai Qcr QJ Qac QPZ QvE QDt QO5 QhD Qaa QaI Qm3 QN QdC QG Qks Qae Qbf QiK Qau Qad Q5T QcfN QcfP QcfQ Qh5 Qi1 Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YioI input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y8 s ->
(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,sel b len ->X b len) ->
(forall en mid,reached YA s Ybo en ->lower<=clock mid ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->YYw en en bs tx msg fence first ->YgzZ en mid rec ->Yaz en ev rec ->Y8 en ->YoH en ev rec ->Layout en ->G en ->G mid/\Ycl mid) ->G t/\Ycl t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out&O&Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y8 h)by(change(Y8(Yl h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ying cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Buf Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(Yinh cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto)Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E(tgt&Path0)Data0 Ret Reach Act Same0 Call End Args Live(Q&Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex&Obs) &_).
pose proof(Yep pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:YoH en ev rec).
{ intros p Cell;apply(YOQ s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaM en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YpA s en ev rec _ _ Chain(proj1(YpS _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:Y8 en).
{ unfold Y8,YaK;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
destruct(Yini input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E(proj2(proj1 Reg)))as(Tables&LogName&Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YYi h pre v en ev f0 tgt bs tx msg fence first Knd(path_mapped _ _ _ _ Ms Hit)Fr Ev Path0 Data0 Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B&_).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros other R.
refine(Yi0 pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybv en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:YYw en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:Yln pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ St Ga Log(Yyv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Heap Q)
(YimX bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en(YQ _ _ _ _ E(path_mapped _ _ _ _ Ms Hit))Heap Reg)).
refine(Ygzb en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qcfi.
Module Qcfj.
Import Q5T QcfN QcfP QcfQ Qh5 Qi1 Qcev QcfE Qceu QcfF QwJ Qdz QdX QbF QaA Qaj Q65 Qb8 Qaz QcfB Qcec QcfC Q8r Qbn Qdo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QbcQ QbcS Qb6 QTS QbYD QHu Qar QbRQ Qb5 QY QT Qpg QcLs QYF Q8d QPi QcLt Qb0 Qes Qan QaJ QZ Qap QbU QAU QbV Qf1 QbK QaD QcMC QaU Qrs QRH QpP QQ QbS QjI QbO QE1 QbRP Qab Qai Qcr QbF2 Qao QJ Qac Qah Q7F QcXf QDt QcRj QcRo QhD Qk7 Qaa QaI QN QG Qae QAs QEs QPe QbRO QiK Qau Qad.
Open Scope N_scope.
Import Qm1 Qla Qas.
Section TrackCache.
Context(cacheTag:YgB).
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YioJ input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=YaA op in
Ygl start YA s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached YA s(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->Yba start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y8 s ->
(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YD5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->G t/\Ycl t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(Yn _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:Y8 h)by(change(Y8(Yl h));rewrite Eq;exact Arena).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yinj cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Bh Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2)as Prefix.
refine(Yinm cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live(Q&Reg)LogEq Ret Fin.
pose proof Live as((Ex&Obs) &_).
pose proof(Yep pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:YoH en ev rec).
{ intros p Cell;apply(YOQ s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yj s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yj x ev 88)Eq:Yj h ev 88=Yj s ev 88),<-LogEq.
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaM en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YpA s en ev rec _ _ Chain(proj1(YpS _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(Yinl cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D(Yn _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N(proj1 Work)ltac:(lia) (fun b len W=>Cover b len(or_introl W))Q Reg).
Qed.
End TrackCache.
End Qcfj.
Module Qcfk.
Import Qae QcZq QccN QceX QkO Qlz QceZ QcN Qcu QbNK Qce Qsi QGC QbXl Qb9k QeE Qag QbP QbF Qap.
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
Import Qjt QbXn QbVP QbVJ Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qao QJ Qo6 Ql9 QN Qas SiteTracker Qad.
Import QcX9 Qcbh QhD QbW3 QaR QaA Q2P QiI QSw Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Context(cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u.
Let Reads:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=F).
Lemma YioK(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->Ya5 x ev rec ->Step z/\G z/\Reads z/\Ya5 z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(YijW o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post&Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(YimO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi
ltac:(now rewrite Bytes)BsO TxO FenceO(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj(proj1 Reg)(conj(proj2 Reg)(YOA x dir _ _ X owns Incl Rx)))))as(Rz&Lz&_).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)X y z Mx(YnB _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf8P(Yi guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(Yi guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(Yfyq y z ev rec scratchStart Fr Pf _(QGC.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (Yh7 x y ev rec eq_refl Stack)).
intros k In.
destruct(YgS3 y z ev a _ v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
+now rewrite(f_equal(@globals 64 _)Same:globals z=globals y).
+rewrite(f_equal(@globals 64 _)End:globals z=globals fin).
assert(C:code entry=Yh)by exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx)).
rewrite(YWB entry fin _ C SetCall k In).
now rewrite(f_equal(@globals 64 _)Start:globals entry=globals y).
Qed.
End Warm.
End Qcfk.
Module Qcfl.
Import QbO QccP QbNK.
Import QaI QccO QbTn Qceo QcZq Qlz Qcn QeE Qag QbP Qae Qm5 Qawr Qee QbgQ QL9 Qfa Qan QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah Q98 QTG QUV Qaa QaR QN Qaq QkC Q7L QG Qad Qcej Qcek Q2b QwJ QaA QbF Qar QcN Qcu QdX QceZ Qms QoF QEL Qaz Qfo Qce QaU Qdz Qac Qb0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt Qhe QbhM QHV Qee Qb6 QiA Qar QT QU Qan QaJ Qaj QaD QgB QQ Qa6 Qs4 Qn5 Qab Qai Qao QJ Qb8 Qac Qo6 QWO QnS Qaa QN SiteTracker QG.
Import QcX8 Q98 QcOi QcPT QhD QSw QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YioL input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya5 x ev rec ->C z/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R(out&Init&Origin)Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post&Keep).
split;[exact Post|].
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Visit.
assert(O:Ygl start(Yi guestFn_get_account)y)by(exists out;exact(conj Init(Yn _ _ _ _ _ _ Origin Path))).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:Ycv bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New). }
split.
- destruct K as[Sep|Created].
+refine(Yimg _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A _(proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(Yimi call bs pl rows n bo arr tx log builder msg fence first dst key(Yej call bs tx msg fence first _ owns Rc(fun p len H=>Cover p len(or_introl H)))Lc GapKey Slot Sep).
+exact(Yimk input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key
D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A Created(proj1 Gy)(proj2 Gy)).
- split.
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_get_account)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High _ watch Cell;apply Keep;split;[unfold YB in Cell;lia|exists base,len;auto].
+destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(Ywn bs tx msg fence first y key K Reads)as Query.
assert(Phase:YGz true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(Yi3u y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(Yfyq y z ev rec(w2n ev)Fr(N.le_refl _)_ _(Yh7 x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(Ys7 y z _(proj1 Mx)Run _(or_introl eq_refl)).
-- exact(Ys7 y z _(proj1 Mx)Run _(or_intror(or_introl eq_refl))).
-- exact(Ys7 y z _(proj1 Mx)Run _(or_intror(or_intror(or_introl eq_refl)))).
-- exact(Ys7 y z _(proj1 Mx)Run _(or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(YKR y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
*intros q Big;exact(YIW input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first
D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)Big)U P Run Bound).
Qed.
End Qcfl.
Module Qcfm.
Import QbO QccP QbNK.
Import QaI QccO QbTn Qceo QcZq Qlz Qcn QeE Qag QbP Qae Qm5 Qawr Qee QbgQ QL9 Qfa Qan QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah Q98 QTG QUV Qaa QaR QN Qaq QkC Q7L QG Qad Qcej Qcek Q2b QwJ QaA QbF Qar QcN Qcu QdX QceZ Qms QoF QEL Qaz Qfo Qce QaU Qdz Qac Qb0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt Qhe QbhM QHV Qee Qb6 QiA Qar QT QU Qan QaJ Qaj QaD QgB QQ Qa6 Qs4 Qn5 Qab Qai Qao QJ Qb8 Qac Qo6 QWO QnS Qaa QN SiteTracker QG.
Import QcX8 Q98 QcOi QcPT QhD QSw QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QEy Qjt QD4 QCd QOM QOi Qee Qb6 QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qts QJ Qb8 Qac Qao Qah Qo6 QMk QN7 Qaa QN QdC SiteTracker QG Qaz Qbv.
Import QJj QccL QhD QcI Qaq QaR Qas Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Import QccM Qcf7 QbhT QbXe QcHW Qas Qc7.
Theorem YioM input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ybt s log ->Ya5 s ev rec ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl boot main s ->Ybc boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya5 x ev rec ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init(Journal&Cap)AtStart G R(out&Out&Origin)Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Words:forall base len watch,X base len ->YB base len watch ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(YijV input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work O C ltac:(lia)ltac:(destruct C;lia)Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp&parts&records&zones&index&H&Seed&Read).
destruct(Read(Yx index)88(or_intror(or_introl(conj eq_refl eq_refl))))as(O&Lo&Hi).
exact(proj1(Words _ _(Yx index)O ltac:(unfold YB;lia)Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbH))).
{ assert(Keep:keeps_key(strlit "journal_cap")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj2 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Seg.
pose proof(Yn _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)as Sy.
split.
{ pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(YinS input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key(ev+n2w 240)%w
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(Yn _ _ _ _ _ _ Origin Seg)))Visit Room Cover
eq_refl eq_refl Sy RR(conj Jx Cx)Bounds GapKey(proj1 Gy)Call Bound(proj2 Gy)). }
split.
+destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yhw(Yi guestFn_move_ether)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(Yi guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_).
pose proof AtStart as(_&_&_&b0&ht0&cap0&fp0&sp0&_&_&_&_&_&_&_&P0&F0&_&Le&Top).
destruct(YgpY input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w
D U P Visit Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl Sy RR)as(_&_&_&_&High).
refine(Yfyq y z ev rec(w2n ev)Fr(N.le_refl _)_ _(Yh7 x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply(Yhsm y z _(proj1 Mx)Call);cbn[Yhsk List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(Yhsj y z sp v Mx Ptr Call)|symmetry;exact Ptr].
*intros q Big;pose proof(N.le_trans _ _ _(proj1 Fr)Big)as Hi.
refine(High q Hi(YgRi input ctxt initial k h q lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi _ move y z _ Into Call Bound)).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End Qcfm.
Module Qcfn.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs QcZq.
Theorem YioN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:mapped s ->YGt s bs tx msg fence first hp old fresh warm owns ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yax s ->Ye4 dir(w2n arr+128) (w2n tx)sel s ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax t/\Ye4 dir(w2n arr+128) (w2n tx)sel t.
Proof.
intros M Layout(_&Cat)Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+refine(YieQ s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+refine(Yidr s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;apply Low;pose proof(Span b len P)as(_&_&Hi).
unfold YB in C;lia.
- split;[exact(YiPr s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links)|].
refine(YMu dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YB in Cell;lia.
Qed.
End Qcfn.
Module Qcfo.
Import Qcfn QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo.
Import QcZs QcZq QceZ QccS QbZ3 QbXb Qce QbNK Qbuq Qij QcI Qbk5 QbkT QbXS QbWX QbkU QbkV QbkS QbSD Q6P Qbgy Qyq Qar QY QT Qag Qa2 Qap QfQ QaF QaD Qd6 QQ Qab QJ Qm3 QN Qaq QG Qae QZ Qwc Qb8L QbWZ QbP QmA Qea Qvv QbqY Qqz.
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
Import Qjt QDc QbYO QbkR QbXf QbhV Qee Qb6 QHf QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai QJ Qo6 QMk QcXB Qaa QN Qaq QdC Qas SiteTracker QG.
Import QcXC QhD QbWZ QbkS Qbhd Qac Qao QaR Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YioO input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya5 x ev rec ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(Yijb input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Yb8 s y bs tx msg fence first).
{ intros X0 RT;exact(Ya4 x y _ _ _ _ _ eq_refl X0(proj1(Rel X0 RT))). }
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as((Runtime&Cat) &Links).
destruct Runtime as(hp&old&fresh&warm&Layout).
pose proof Layout as(H&Align&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wm&Gr&ND&Bounds).
assert(Lay:Ygq y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready&Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(YgOd y z _ hp v(or_introl eq_refl)Mx H Align Lim Call)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbI _ _(Ybx key 10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end. }
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(Ygur input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay(or_introl Cell)Call). }
destruct(YioN y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp top old fresh warm X
Mx Layout(proj1(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))Links(YnB dir(w2n arr+128) (w2n tx)X x y eq_refl Covered)Pt Al Span Keys Dom Byte Keep(fun p H0=>proj2(Words p H0)))as(Gz&Lz&Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(Yfyq y z ev rec(w2n ev)Fr(N.le_refl _)_ _(Yh7 x y ev rec eq_refl Stack)).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbI _ _(Ybx key 10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end.
+intros a0 Above;exact(YgRb input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim(or_intror(N.le_trans _ _ _(proj1 Fr)Above)) (YgV6 s x ev rec a0 Packet Fr Header Above)Call).
Qed.
End Qcfo.
Module Qcfp.
Import QbP.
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
Import QbXV QbYS QDc Qb6 Qbhd QSn QEM Qd0 Qcs QY QT QU QDA QXR Qb9z QzS QAT Qcc Qsq QZ Qap QfQ QaF QAK QbCv QQ Qiw Qab Qbl Qao QJ QeN Qkk QWw QN QyQ Qip SiteTracker QcY QhO Qae Qam Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbhe Qcfn Qce QbNK Qlz QcN Qcu Qbuq Qag Qa2 Qev QaF.
Import ListNotations.
Theorem YioP {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yj s ev 136=Word tab ->YrW tab ok on oo ev stride oc ->YmV s tab ok on oo oc size stride ->w2n rec+104<=w2n oo ->QbXV.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YQt s tab a ->memory x a=memory s a) ->mapped x ->Ygg x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->Yb8 s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=F)in
YH ev ->G x ->Read x ->Ya5 x ev rec ->G t/\Read t/\Ya5 t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yc3 x h z P Z)as Id;subst z.
assert(Rx:YmV x tab ok on oo oc size stride).
{ apply(YUN s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Yc3 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YGG(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
intros Pre Low G Read Fr((Tables&Cat) &Links)C0 Stack.
pose proof Tables as(h0&old&fresh&warm&Layout).
pose proof(Yc3 x h h0 P(proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keys:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbI _ _(Ybx name 10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end. }
assert(Post:Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax t/\Read t).
{ refine(YioN x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel
M Layout(conj Tables Cat)Links C0 Pt Al(conj More Cap)Keys D Byte _ Low).
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&W&Gr&_).
intros a A0.
assert(Fz:YfQf x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfQg x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(Yf9P x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Ygpv s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg&L&New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(Yfyq x t ev rec(w2n ev)Fr(N.le_refl _)_ _ Stack).
- intros nm[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbI _ _(Ybx name 10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end.
- intros p Big;refine(Yf7n x t tab ok on oo key p oc size stride value ret Rx M T K V Run(N.le_trans _ _ _(proj1 Fr)Big)_).
destruct Order as(Floor&O&N&Kt&Tab);unfold YFl,Yth;lia.
Qed.
End Qcfp.
Module Qcfq.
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
Import QbXV QbYS QDc Qb6 Qbhd QSn QEM Qd0 Qcs QY QT QU QDA QXR Qb9z QzS QAT Qcc Qsq QZ Qap QfQ QaF QAK QbCv QQ Qiw Qab Qbl Qao QJ QeN Qkk QWw QN QyQ Qip SiteTracker QcY QhO Qae Qam Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcfp Qce Qlz QcN Qcu QceZ QccR.
Import Qjt QbYP QDc QbYO QbkR QbXf QbhV QbhX Qee Qb6 QHf Qbhd QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QcLA QaD QQ Qa6 QbO Qab Qai QJ QcX6 QMk Qaa Qm3 QN Qaq QdC Qas SiteTracker QG.
Import QccQ QhD Qbhe Qo6 Qac Qao QaR Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YioQ(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet(stop:word 64)sel:mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->QbXV.covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Yb8 s x bs tx msg fence first ->
(forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
G x ->Read x ->Ya5 x ev rec ->G t/\Read t/\Ya5 t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(YioP s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret
pl rows n bo arr log buf cell dir floor owns packet(w2n stop-w2n packet)sel
Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run(YeO s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))Low Fr(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(YnB dir(w2n arr+128) (w2n tx)sel x y eq_refl Covered)(Yh7 x y ev rec eq_refl Stack)).
Qed.
Theorem YioR input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya5 x ev rec ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya5 z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(YijZ input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(Yi0 u w bs tx msg fence first own0(Pre own0 Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(Ygun input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3E input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y0g input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(YioQ s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
pl rows n bo arr log buf cell dir floor owns packet stop X
Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call Prev(fun p H0=>proj2(Words p H0))Reg Covered Stack).
Qed.
End Qcfq.
Module Qcfr.
Import QDc Qb47 QhN Qkx Qe5 Qac QaG QZ QY QaL QbUE QbUi QbUh Qce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QOZ QbUC QbUD QiA QT Qag Qcc Qap QbU QaU Qbn QAK QpQ QQ QbS Qfb Qab QdT Qah Qao QJ QhC Qaa QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma YioS {F}(h x z:state 64 F)ev rec q r:code h=Yh ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YOC q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaX r ->Ya5 x ev rec ->Ya5 z ev rec.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YlJ(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qah.YlJ Qac.YlJ];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf7 _ NoCalls q Read x z r(Yc2 _ _ _ _ C At)Run)as Eq.
exact(Yh7 x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Yvv _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YgL8 x z ev rec(proj2(Ybl _ _ _ _ Run))_ Live).
intros j J;unfold QY.Yj.
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YioT {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yln x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YMx ->lreach opcode h site x ->YN site f args ->P x ->Ya5 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z/\Ya5 z ev rec) ->P h ->Ya5 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t/\Ya5 t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW L))Ev). }
refine(YEt opcode h(fun u=>P u/\Ya5 u ev rec)YOC YCN M _ _ _ destruct_checked r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(Yh7 x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(YioS h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgRX h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(Yh7 x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgL9 x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y4s x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(YWb x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px)|].
destruct(YcD x z(strlit "to_address_masked")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Look:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Look)as ->.
pose proof Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx) (Active site x L)ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G&W).
refine(YgL8 x z ev rec G _ Sx).
intros j J;unfold QY.Yj;apply W;left;cbn[List.In]in J.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgRY f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qcfr.
Module Qcfs.
Import Qcfr QDc Qce Qab QaI QaA Qcea.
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
Import QbgV QbN4 Qxl Qbgh QbTq QbTt QbUE QbTu QbN0 QEP Qar QT Qcc Qap QaD QaU QAK QQ Qa6 Qao QJ QhD QvA QN SiteTracker Qaz Qbv Qad.
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import QoF Qms QcW5 Qceb QceZ QcZq Qlz Qar QcN Qcu Qdz QbF Qae Qad Qac Qaq.
Import QceV Qb4C Qwh QOZ.
Theorem YioU(h t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->mapped h ->YH ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site f args x body ls rt v z,List.In f YMx ->lreach opcode h site x ->YN site f args ->I x ->Ya5 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z/\Ya5 z ev rec) ->I h ->Ya5 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t/\Ya5 t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YMu dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->Yln x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(YioT h t ev rec I r lower M(proj1 Stack)Fr Move Writers Init Stack Run Good Time).
Qed.
End Qcfs.
Module Qcft.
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
Import Qjt QDc QbYO QbkR QbXf QbhV Qee Qb6 QHf QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai QJ Qo6 QMk QcXB Qaa QN Qaq QdC Qas SiteTracker QG.
Import QcXC QhD QbWZ QbkS Qbhd Qac Qao QaR Qae QccE QccM QccN QccO QccP QccR QccS Qb8 QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Qcfk QcfI Qcfl Qcfm Qcfo Qcfq Qcfs QwJ QdX Qdz Qlz QcN Qcu QbF QaA QbO Qce QaU Qaz QDc.
Theorem YioV input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ybt s log ->Ya5 s ev rec ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
Ygl boot main s ->Ybc boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->
(forall p len,X p len ->owns p len) ->YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->forall h t r,reached main s opcode h ->Yl h=Yl s ->Yjc h bs pl rows n bo arr tx log buf msg fence first ws kb X ->G h ->R h ->Ya5 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\Ya5 t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
assert(Base:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result))
(YioU h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X
Sub Room Mh Fr Before After _(conj Seed(conj Gh Rh))Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here(Old&Reg&Covered)Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(YioK s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet(w2n stop-w2n packet)owns
h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yine input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YioL input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound
Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YioM input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YioO input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)Base
h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YioR input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End Qcft.
Module Qcfu.
Import QcKJ QcKK QcJp QaJ QbTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbMS QbHg QbMR QbHy QbHd QbHz QbHx QT Qh2 QQ Qab Qai Qcw QiF Q2M Qao QJ QaV Qb8 QJe Qaa QN SiteTracker QG QbMT Qaqh QbHa Qae QJO Qau Qad QcF.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Theorem YioW input ctxt s0 k sys s h lower ws item x z v sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo s h ->w2n h<=w2n Yz ->YbX s h ws item ->lower<=clock(snd(evaluate(Ycq,s))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->reached Ycq s YJe x ->YlP sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(YJe,x)=(Some(panSem.Return v),z) ->Yu9 x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(Yn _ _ _ _ _ _ Sys Pre)as H.
pose proof(Yn _ _ _ _ _ _ H At)as RootX.
pose proof(Yn _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaO _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(Yfhn x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Yac _ _ _ _ L)as LocalSite.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaO _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdQe site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(YkO YdQe start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
- assert(Trie:Yfwa x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(QiF.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(Yhya input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp&Heap&Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:Y8 e).
{ refine(YkO YfhG start e YvT lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yfi6 e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(Yfiw input ctxt s0 k x floor D RootX High(Yi0u input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+intros a A;exact(Yi0v input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbe QbTG QbHd QbBg QT FirstDirectRows Qh2 QQ Qab Qai QdT QiF Q2M QJ Qb8 Qah QdN QhC QJe Qaa QN SiteTracker QG Qae QJO Qad QcF.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Import HostMemory.
Import ListNotations.
Theorem YioX input ctxt s0 k sys s h lower ws item t ret sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo s h ->w2n h<=w2n Yz ->YbX s h ws item ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YlP sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yu9 s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yu9 s x floor).
assert(Same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YfJh Ycq s P Same YgIy _ Ms(proj1 YgIz)_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(Yc2 _ _ _ _(proj1 Ms)L)as C.
rewrite<-(H a High).
unfold YgIy in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcD x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Fn:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YJe,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(Yfhi s x Ycq sp site Ms Ptr(proj2 YgIz)L)as K.
exact(YioW input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(QiF.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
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
Import QGo Qjp QIx QbXh QhH QbZD Qxl QbSX QbTI Qwc QbT1 Q9Q Qbgk Qbgf Qb6 Qqz QbNb QbNK QDN QbNG QbTF QbTH Qb9G QbgY Qb9I Qar QT Qa2 QU FirstDirectRows Qan Qr8 Qap Qaj QaD QlU QQ Qa6 Qab Qai Qg2 Qce Q2M QfZ QJ QaV Qb8 Qgl Qac QJe Qaa QaI QN Qas QG Qaz QbNT Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YioY input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycq before ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YH ev ->Ya5 mark ev rec ->mapped mark ->Yao mark bs pl rows n bo arr tx log builder msg fence first ->YbG mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ygz mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yl before=Yl marked ->evaluate(Ycq,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya5 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgIv mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(Yqw marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(Yfyq before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgIw before done_ top v(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YioX input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem YioZ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YH ev ->Ya5 c ev rec ->Yao c bs pl rows n bo arr tx log builder msg fence first ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya5 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YZ2 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yqw c t ev rec Frame Live).
- apply(Yqw done_ t ev rec Exit).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YioY input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yqw c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhU c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(YhM c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End Qcfu.
Module Qcfv.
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
Import QaA QbgV QbNC QGo Qjp QbMi Qb8m QbMa Qb91 QbMh Qwc Qb8q QbMc Q9Q Qb6 Qqz QbNK QDN QbNH QbNJ QbN0 QbEk QbNI QbgW QbEl QbEj QbMe Qar QY QT QBQ QU Qbc QnK QdI FirstDirectRows QsD Qsq Qvl Qan Qr8 Qap Qh2 QaD Qsi QQ Qa6 Qab Qbs Qce QJ Qac QiI Qb8E QN Qaq Qas SiteTracker Qaz Qbv QFs QK9 Qb9k Qae Qcp Qay Qamr Qad.
Import QaR.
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
Import list.
Import QbNC QGo Qjp QbZ9 QbZA QbNB QbEl QbZB Qty QbEj QY QT QBQ QU Qbc QdI FirstDirectRows Qvl QZ Qh2 QQ Qa6 Qs4 Q5I Qac QaI QN SiteTracker Qaz Qbv QFs QaQ Qea QaW Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem Yioa {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->Yb1 c tx ->Yf9 c tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
(forall ev rec,YH ev ->Ya5 c ev rec ->Ya5 mid ev rec) /\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\
YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Yao mid bs pl rows n bo arr tx log builder msg fence first/\
Yj mid msg 32=Yj c msg 32/\Yf9 mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Mark))). }
pose proof(YeXw c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfyq c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qvl.YeZ0)as ->.
exact(eq_trans(YWB(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I)
(f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfaV x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(YhU z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgVF c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:Yb1 x1 tx).
{ apply(YhK c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp&_&_&_&_&_&_&_&TF&FM&Top&Fit0&_).
unfold Yj;apply U1;right;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YgVG x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark)|].
destruct(YgVH x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)Rx Fx Lx(proj2 Order)Mx(YaS _ _ _)Mark)as(Rm&Same&Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End Qcfv.
Module Qcfw.
Import FirstDirectRows.
Import QaQ Qcfu Qcfv QaJ Qcu Q9Q QaI.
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
Import list.
Import Qwc Qqz QDN QbNH QbEl QbNN QbNO Qar QT QU Qr8 QaD QQ Qa6 Qs4 Qab Q2M QfZ QJ Qac QN SiteTracker Qaz Qbv.
Import Q5I QbNJ Qjp QGo QbNC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbTI QbMh Qap Qce Qaa QG Qb8 Qai Qad QaV.
Theorem Yiob input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YH ev ->Ya5 c ev rec ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->Yax c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya5 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yao c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(Links bs tx B T)as(Fields&Rows&_).
destruct(Yioa c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb
M Addr Sk Order RM Fields(conj(Rows(Build_record_table 24 52 56 32)ltac:(cbn;tauto)) (Rows(Build_record_table 56 20 24 8)ltac:(cbn;tauto)))Cache Key Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Rm&_).
apply(Yqw last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yqw mid last ev rec Frame Live).
- apply(Yqw done_ last ev rec Exit).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YioY input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yqw mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(YhM mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry)
(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End Qcfw.
Module Qcfx.
Import Qae Qcu Qad QaI Qcby QcZq Qlz QcWx Qdz QcN QaA Qfo Qcn QeE Qag Qab QbP.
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
Import Qjh QbYb Qhe QbZ8 Qb6 QbZN QiA Qar QY QT Qan QaJ Qap Qm5 QgB QQ Qs4 Qn5 Qai Qao QJ Qb8 QeI QcKj QcKY QhD QvA QcWw Qaa QaI QN SiteTracker QG Qad.
Import Q7i QcWZ Qcbx QaD Qaq Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yioc input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbO bs tx log bo arr floor ->G x ->R x ->G z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(YiXm input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time(Yej z bs tx msg fence first _ owns(proj1(proj1 Rz))Sub)Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(YSr h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr0&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold Yo in H,Ptr0;rewrite Ptr0 in H;injection H as<-.
destruct(Yhw(Yi guestFn_set_storage)s z(w2n hp)v(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- refine(Yar(Yag false)Yhr _(Yi guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_&JB&BA&_);exact(Hold b len a O ltac:(lia)WordAt).
Qed.
End Qcfx.
Module Qcfy.
Import QbZU QbZd QbTI QbTn Qbh6 QcJj Qce Qap.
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
Import QcI Qhe QhH Qc7v QbTk Qxl QKS Q2F Qb6 Qbbl QDN QbTJ Qar QT QU FirstDirectRows Qan Qr8 Qn9 QaJ Qaj QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qb8 QeI Qah QSr QcWm Qid QeN QnS Qaa QaI QaR QN Qaq Qas QG QaQ Qcu Qad.
Import QY QbUa Qcbv Qcbw QxJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Import Qceo QcZq Qlz QceZ Qdz QcN QaA QbF Qcn QeE Qag QbP Qae Qm5 Qawr QwJ QdX Qaz.
Theorem Yiod input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys
cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let C:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YcL bs target \/Ycb s bs tx msg fence first target) ->Ygl start body s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->G s ->C s ->
(forall en fin,mapped en ->G en ->C en ->Ybw en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->Ya en(strlit "addr")target ->Ya en(strlit "key")kb ->Ya en(strlit "outer")address ->
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,en)=(Some(panSem.Return ret),fin) ->G fin) ->G t/\ (forall ev rec,YH ev ->Ya5 s ev rec ->YE0 s ->Ya5 t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time
Query(out&Init&Origin)Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\YeW account bs target \/Ye6 account tx 8 20 target/\Ye6 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)
(YdO s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgaZ input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJl input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_&JB&BA&_&AF).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(Yimr input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Origin At)))
(Qaa.Yn _ _ _ _ _ _ Visit At)Read ltac:(lia)Space Sub Gap Arg _(proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)X account after Ma(YnB _ _ _ _ s account Entry Cs)_ Dom Byte _ _ _).
- intros h H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yhw(Yi guestFn_get_account_optional)account after(w2n hp)v(proj1 Ma)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yar(strlit "bal_accounts")Yhr _(Yi guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- refine(Yar(Yag false)Yhr _(Yi guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold YB in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:Ya5 after ev rec).
{ pose proof(Yqw s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase&_)|(Resident&_)].
- exact(YgJp input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _ Visit At)Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(Ygor input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _ Visit At)Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(YhyF en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret
Me(YDf en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Tail)as(u&w&hp&outer&registry&count&Width2&Shift&Mu&Ru&Au&Ku&Tu&Selected&Write&Final).
apply(Yqw w t ev rec(eq_trans Exit Final)).
pose proof(Yqw after u ev rec(eq_trans Shift Frame)Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(YgVt u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec
Mu Ru Selected L(Yca en u bs tx msg fence first target(Ya4 en u bs tx msg fence first Shift)Created)Au Ku Tu(Width2(Width Four))Fr StackU Write)).
- exact(proj1(YgVe u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec
Mu Ru Selected L Pos Au Ku Tu(Width2(Width Four))Fr StackU Write)). }
refine(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next)
(YnB _ _ _ _ after en Frame Ca)
(YDf en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)Ad K Ox Pos Tail).
Qed.
End Qcfy.
Module Qcfz.
Import Qa7 Qc5Q.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbP QdW QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO Qfo Qd6 Qar QeE Qag Qdz Qac Qad.
Import panProps.
 
Theorem Yioe {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yax u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->YbO bs tx log bo arr floor ->mapped s ->G s ->Ye4 dir(w2n arr+128)(w2n tx)X s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->
(forall q,List.In q items ->Yaw X q) ->YFS s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->eval s YDH<>Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_)Away(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Hit Run.
destruct Choice as[Bad|(r&I&W&Pair)];[contradiction|].
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YGt s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(Lay:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(Qfo.Yej s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Align&Grow&HitId&_&_&Gt&Keep&Peers).
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
assert(Cells:forall a,Yh8 bs tx msg active a ->memory t a=memory s a).
{ intros a[C|[C|[C|(q0&b&len&InQ&Sg&C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[left;right;auto|right;lia|unfold YB in*;lia].
- exact(Peers q0 b len a(List.in_or_app _ _ _(or_intror InQ))Sg C). }
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i&b&n0&Ii&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yar(strlit "bs")Ydm _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yar(strlit "ts")YhWu _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+exact(YieQ s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+refine(Yidr s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix M Cat Full Cold Pt(proj1 Grow)_ _ Dom Byte Frozen _).
*refine(Yar(strlit "bal_accounts")Yhr _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(or_intror O)_ C);right;lia.
- exact(YiPr s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End Qcfz.
Module Qcg0.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Open Scope N_scope.
Import QGl Qb8y Qfh Qa3 Qaq Qae.
Lemma Yiof {F}(s:state 64 F)tx fresh address tab off:List.Forall2(YaR s tx)tx_rows fresh ->List.NoDup(map Yx fresh) ->Yj s tx 32=Word address ->List.In off[8;24;40;56] ->Yj s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a/\record_offset a=off/\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32)
|exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];repeat split;discriminate. }
destruct Row as(i&a&A& <- &Diff).
destruct(YDQ _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YDQ _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v&V& (_&Sv) &_).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Lemma Yiog {F}(s:state 64 F)tx old fresh warm address:List.Forall2(YaR s tx)tx_rows fresh ->List.NoDup(map Yx((old++fresh)++warm)) ->Yj s tx 32=Word address ->
(forall r,List.In r old ->Yx r<>address) /\
(forall i,List.In i[8;24;40;56] ->Yj s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply YMR in Unique as(U&_).
split.
- intros r I;destruct(Ybn s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(pre&item&post&Eq& (_&V) &_).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qb8y.nodup_app_apart Yx old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply YMR in U as(_&N).
exact(Yiof s tx fresh address address i Tr N Slot I V eq_refl).
Qed.
Lemma Yioh {F}(t:state 64 F)(hp top:word 64)r q:Ybd t top q ->Yx q=Yx r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->forall b len,YZ q b len ->YZ r b len \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Id[->|Low]b len Seg;[now left|].
destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End Qcg0.
Module Qcg1.
Import QLu QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QwT QbTf Qas.
Import ListNotations.
Definition Yioi(row q:table_instance):=if decide(Yx q=Yx row)then row else q.
Lemma Yioj(row:table_instance)xs:
(forall q,List.In q xs ->Yx q=Yx row ->Yau q=Yau row/\table_stride q=table_stride row) ->List.Forall2 Yczw xs(List.map(Yioi row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold Yczw,Yioi;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.
Lemma Yiok row xs q:List.In q(List.map(Yioi row)xs) ->
(q=row/\exists r,List.In r xs/\Yx r=Yx row) \/
(List.In q xs/\Yx q<>Yx row).
Proof.
intros M;apply List.in_map_iff in M as(r& <- &I);unfold Yioi.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.
Lemma Yiol {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:YGt s bs tx msg fence first hp old fresh warm owns ->forall(t:state 64 F)stop,Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB bs 80 a \/YB tx 72 a \/YB msg 176 a ->memory t a=memory s a) ->
(forall q,List.In q((old++fresh)++warm) ->Yx q=Yx row ->Yau q=Yau row/\table_stride q=table_stride row) ->Yc1 t stop owns(row::YSM row((old++fresh)++warm)) ->YGt t bs tx msg fence first stop(List.map(Yioi row)old)(List.map(Yioi row)fresh)(List.map(Yioi row)warm)owns.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(Yioj row old(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as O.
pose proof(Yioj row fresh(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))as T.
pose proof(Yioj row warm(fun q I=>Sizes q(in_or_app _ _ _(or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(Yczz t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+refine(Yczz t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Yczz t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- refine(YwW t stop owns _ _ _ Group).
intros q I;rewrite<-!List.map_app in I.
destruct(Yiok _ _ _ I)as[(-> &_)|M];[now left|right;now apply YrU].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite<-!List.map_app,<-(Yd00 _ _(Yioj row _ Sizes));exact Unique.
Qed.
End Qcg1.
Module Qcg2.
Import QBD.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK QaW Qa3 QaR Qn0 QkS Qj7 QiG Qayc Qd6 QRu Qaxm Qjs QdW Qdc Qd8.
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
Import Qdh QaA Qfo QXe QbP Qar Qjs Qhz QT Qa2 QU QdW QBg Qxq QiG Qt6 QkZ QQ Qw5 QbKJ Qac QcYt Qb8b Qb8c QPm QcN Qkt Qoy Qjq QaR QN Qaq Qas Qae Qa3 Qep Qm0 QIk QbA Qd8 QcJm QmA QaI Qk4 Qdz Qaz Qad QkL QaD Qb9 Qcj QkB QYw.
Import QfO Qlz Qj7.
Open Scope N_scope.
 
Import Qcg0 Qcg1 Qb4I Qb4S Qb8E QLu Qa3.
Theorem Yiom {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:mapped s ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YGt s bs tx msg fence first hp old fresh warm owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YGt t bs tx msg fence first top(List.map(Yioi row)old)(List.map(Yioi row)fresh)(List.map(Yioi row)warm)owns ->Yj s tx 32=Word(Yx row) ->
(forall r,List.In r(old++fresh) ->Yx r=Yx row ->row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->Yx r<>Yx row ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->YqI s dir ceiling more others zs ix ->
(forall b len,Yen s hp dir more others zs b len \/YZ ix b len ->forall a,YB b len a ->memory t a=memory s a) ->Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway)
(Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte(m&Alt&AltLimit&Id&Live)Keep.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybd s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(Yiog s tx old fresh warm(Yx row)Tx ND Slot32)as(NoBlock&NoMark).
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&_&PostGroup&_).
set(new:=List.map(Yioi row)old++List.map(Yioi row)fresh).
assert(ReadyNew:forall q,List.In q new ->Ybd t top q).
{ intros q I;exact(proj1(proj1 PostGroup q(in_or_app _ _ _(or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\Yx q=Yx r/\
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite<-List.map_app in I.
destruct(Yiok _ _ _ I)as[(-> &r&Ir&IdR)|(Iq&_)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold Yo in A;rewrite Ptr in A;injection A as<-.
assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ Live)
(YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YhbS parts records others zones)as Shrink.
set(common:=fun v=>records v/\others v).
pose proof(YhbR s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,Yen s hp dir parts common zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YvX s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=Ywc parts hp top).
assert(Shape:ext=parts \/ (ext=Ypn parts hp top/\w2n hp+24<=w2n top)).
{ unfold ext,Ywc;destruct(decide _);auto. }
pose proof(Yps s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,Ycx parts records zones b len ->Ycx ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p&size&Cover&L&R) &Separated).
split;[exists p,size;split;[unfold ext,Ywc;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(Yioi row)old),(List.map(Yioi row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(Yf2S t top _ owns _(fun b len P=>Sub b len(or_introl P))_).
refine(YwW t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+intros q I Case.
assert(Pre:List.In q(old++fresh) /\Yx q<>Yx row/\
(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx q))).
{ destruct Case as[Old|(i&Off&Slot)].
- destruct(Yiok _ _ _ Old)as[(_&r&Ir&Eq)|(O&Diff)].
+contradiction(NoBlock r Ir Eq).
+split;[apply in_or_app;now left|auto].
- assert(SlotS:Yj s tx i=Word(Yx q)).
{ unfold Yj in*;rewrite<-Slot;symmetry;apply Cells.
unfold YB;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite<-List.map_app in I.
destruct(Yiok _ _ _ I)as[(-> &_)|(O&Diff)].
+contradiction(NoMark i Off SlotS).
+split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq&Diff&StrongQ).
exact(YeOE s t hp top q(Strong q Iq StrongQ)Grow Dom Byte(fun b len a S=>RowWords q Iq Diff b len a S)).
+split.
*intros q I;destruct(Pick q I)as(r&Ir&Eq&Move).
exact(YetT s t hp top dir parts common zones r q Both(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I)Eq Move).
*split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(YeOE s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++intros b len c k[Prefix|[Record|(q&I&Seg)]]Sg.
**exact(Apart b len c k(or_introl Prefix)Sg).
**exact(Apart b len c k(or_intror(or_introl Record))Sg).
**destruct(Pick q I)as(r&Ir&Eq&Move).
destruct(Yioh t hp top r q(ReadyNew q I)Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(Yeto s hp index Ready c k Sg);lia.
++split;[exact Scratch|split].
**intros b len P;exact(Extend b len(Safe b len P)).
**split.
--- destruct Floor as(L&R&Z);split;[exact L|split].
+++intros ad[AA _];exact(R ad AA).
+++intros ad k b len[AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++destruct Regions as(C&D&E&G&I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End Qcg2.
Module Qcg3.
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
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip QaS Qab QFF QZW QyJ Qadj Qbji Qb9.
Theorem Yion {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->YzJ s hp outer key ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall last row,Ybd t last row ->Yx row=Yx outer ->row=outer \/table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(YYF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiS s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YV in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:YaP en next outer)by exact(YqT en hp next outer(Yeq s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:YaP fin next outer ->row=outer).
{ intros Same;exact(Ya8 t last next row outer Ready(proj1(Yib fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,YaP fin ht(relocated_row outer next ns ord) ->table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(Ya8 t last ht row _ Ready(proj1(Yib fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High&KeyFit)].
2:{ destruct(YdGF en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:Yd7 en(Yx outer) \/YoU(Yx outer)next(array_keys a)(array_nodes a)(array_order a)(YcX a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yd7,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(Yd6B en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(YeKl en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
+left;exact(Same OldRow).
+right;exact(Move ns ord ht Moved).
Qed.
End Qcg3.
Module Qcg4.
Import Qa9 Qa3 QbTO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaB QbTP QbTR QeH QT Qag QU Qa7 QaD QQ Qawu QaI QN Qaq Qas QEg QDo Qae Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation js:=(Yi guestFn_jset).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbTO QY QT QU Qawy QcQ QKR QZ QzJ QaD QaH QQ QJS QFw Qac Qawu QQe QI9 Qbh QaI QN Qaq Qas QMO QDo Qae QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbji QbZT Qcg3.
Local Lemma Yioo {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
YaP t top row/\Yc1 t top owns(row::peers) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr[Q|[High End]]T K V Group Ne Bounds Log Run.
- exact(YgJC s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(YgVb s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.
Local Lemma Yiop {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->evaluate(Ypz,s)=(None,t) ->exists top row src,Yo t top/\YaP t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\Yd7 t(Yx src) /\
Ya t(strlit "inner")(Yx src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
Yc1 t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Ypz in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIq,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeId s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeKh mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YQ _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Yc1 en h owns(target::src::peers)).
{ eapply(YkI mid en h h owns _(YeZ9 mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaP en h target).
{ apply(YqT en hp h target);[apply(Yeq s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YB0 s hp target b len Tr Seg);unfold YB in W;lia. }
assert(Qe:YzJ en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated&Pre&Apart)].
- left;unfold Yd7,Yj;rewrite Old;[exact Z|].
pose proof(YB0 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yx target<>Yx q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(Yioo en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Rel:row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:Yaw(fun b n=>b=log/\n=YJ)target).
{ intros b n c k[-> ->]Seg;exact(proj2(proj1 Group target(or_introl eq_refl))_ _ _ _ Log Seg). }
destruct(Yion en fin h log target key hp rv Re He(proj2 Span)ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Away Qe Me Tab Key Val Ev top row(proj1 Done)Id)as[Same|(Stride&High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,YZ src b len ->YB b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yan mid(Yx src)24(n2w 0))by(rewrite Addr;exact(YeKs s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeLC mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
split;[exact(Yib fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(YqT t h top src(Yeq mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yd7,Yj;rewrite(Same(Yx src)88);[exact Empty|left;auto|].
unfold YB;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(YkI fin t top top owns _(YeZ9 fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YB in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(Ycw s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YB in W;lia))).
Qed.
Theorem Yioq {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->Ya s(strlit "key")valuekey ->eval s YDH=Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists top row src,Yo t top/\YaP t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\
Yc1 t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypz,s)=(None,u))in Sel.
destruct(Yiop s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&TrRow&Rel&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y5t k ->keeps_key k Ydm Ypz=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yar _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgJF u t h log src valuekey ret owns(row::peers) (YQ _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
assert(EndRow:YaP t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
apply(YqT t h top row);[apply(Yeq u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a(or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qcg4.
Module Qcg5.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QjS QZ Qd6 Qb9 Qayc QN Qaq Qas QaQ Qae Qea Qbq QaW QeQ Qcp Qcu.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh.
Lemma Yior {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:YGt s bs tx msg fence first hp old fresh warm owns ->YaP t top row ->
(forall r,List.In r(old++fresh) ->Yx r=Yx row ->Yau r=Yau row) ->
(forall a,YB bs 80 a \/YB tx 72 a ->memory t a=memory s a) ->
(forall r,List.In r(old++fresh) ->Yx r<>Yx row ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yax s ->Yax t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->exists q,Yx q=Yx r/\Yau q=Yau r/\YaP t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(Yx r=Yx row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(YqF t hp top r Grow);apply(Yeq s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YhK s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
destruct(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)as(next&Id&_&Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
destruct(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next&Id&Size&Ready).
exists top,next;split;[exact Stop|split].
+rewrite Id.
destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj Ready(eq_trans Size Wb)).
Qed.
End Qcg5.
Module Qcg6.
Import Qa7 Qc5Q.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbP QdW QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO Qfo Qd6 Qar QeE Qag Qdz Qac Qad.
Import panProps.
Import Qcg2 Qcg4 Qcg5 Qcg1 Qa3 QY.
Theorem Yios {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yax u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->YbO bs tx log bo arr floor ->mapped s ->G s ->Ye4 dir(w2n arr+128)(w2n tx)X s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->YFS s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->Ya s(strlit "addr")target ->Ya s(strlit "outer")address ->
(w2n target<=w2n log \/YzJ s hp outer target) ->eval s YDH=Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Addr Table Query Miss Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YGt s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(Lay:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_&Bounds).
set(active:=(old++fresh)++warm)in*.
destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YzJ s hp outer target).
{ destruct Query as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp wide(outer::rest)).
{ refine(YwW s hp wide active _ _ Gr).
intros q[<-|I0];[exact InO|exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yx outer<>Yx q)by(intros q I;exact(not_eq_sym(proj2(proj1(YrU _ _ _)I)))).
assert(Log:wide log YJ)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(Yioq s t hp log outer target kb ret wide rest
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Done&Rel&Align&Grow&Eq&Size&New&_&_&Gt&Unique&Keep&Peers).
assert(Sizes:forall q,List.In q active ->Yx q=Yx row ->Yau q=Yau row/\table_stride q=table_stride row).
{ intros q I E;rewrite(Ya8 s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->Yx q=Yx row ->row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(Ya8 s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _(or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,YB bs 80 a \/YB tx 72 a \/YB msg 176 a ->memory t a=memory s a).
{ intros a[C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[apply Sub;right;auto|right;lia|unfold YB in*;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->Yx r<>Yx row ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with(q:=r);unfold rest;apply YrU;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yar(strlit "bs")Ydm _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yar(strlit "ts")YhWu _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n Yz)by lia.
assert(After:Yc1 t stop wide(row::YSM row active)).
{ refine(YwW t stop wide _ _ _ Gt).
intros q[<-|I];[right;now left|right;right].
apply YrU in I as(A&D);apply YrU;split;[exact A|congruence]. }
pose proof(Yiol s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+exists stop,(List.map(Yioi row)old),(List.map(Yioi row)fresh),(List.map(Yioi row)warm);exact Post.
+refine(Yiom s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix row M Cat Full Sub Post _ Moves(fun a C=>Cells a(or_intror(or_introl C)))Other Pt(proj1 Span)_ _ Dom Byte Frozen _).
*rewrite Eq;exact(proj2 Slot).
*refine(Yar(strlit "bal_accounts")Yhr _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yar(Yag false)Yhr _(YqD,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(Incl b len O)_ C);right;lia.
- refine(Yior s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt(proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
+intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _(or_introl I))E)).
+intros a[C|C];apply Cells;auto.
Qed.
End Qcg6.
Module Qcg7.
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
Import Qhe QbZd Qb6 Qc7x QY QU Qr8 QaD QQ Qb9 QcJj QaR Qaq Qas Qawr QaQ Qbq QaW Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Import Qcfz Qcg6 Qbji QceZ Qlz QcN Qcu Qar QaA Qdz QEg Qfo.
Theorem Yiot {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X
cell dir floor packet(stop:word 64)(wide:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yax u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) ->
(forall b len,X b len ->wide b len) ->YbO bs tx log bo arr floor ->G s ->Ye4 dir(w2n arr+128)(w2n tx)X s ->mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->
(forall q,List.In q items ->Yaw X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(Yej s bs tx msg fence first X wide(proj1(proj1 Gs))Incl)as RX.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(YnB _ _ _ _ s en Entry Read)as Ce.
refine(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en YDH=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(Yioe en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(Yios en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret
cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVs en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya4 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qcg7.
Module Qcg8.
Import QbTJ QbTI Qce Qcfx Qcfy Qcg7 QceZ QwJ QdX Qaz Qae Qcu Qad QaI Qcby QcZq Qlz QcWx Qdz QcN QaA Qfo Qcn QeE Qag Qab QbP.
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
Import Qjh QbYb Qhe QbZ8 Qb6 QbZN QiA Qar QY QT Qan QaJ Qap Qm5 QgB QQ Qs4 Qn5 Qai Qao QJ Qb8 QeI QcKj QcKY QhD QvA QcWw Qaa QaI QN SiteTracker QG Qad.
Import Q7i QcWZ Qcbx QaD Qaq Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yiou input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbO bs tx log bo arr floor ->Ygl start YA sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) ->
(forall b len,X b len ->owns b len) ->G x ->R x ->
(Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z) /\
(forall rec,Ya5 x ev rec ->Ya5 z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle
G R Sub Bounds(out&InitOut&Root)Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z/\ (forall rec,Ya5 x ev rec ->Ya5 z ev rec)).
{ split;[|exact(proj2 Post)].
refine(Yioc input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads(proj1 Post)). }
destruct Track as(Input&Mode0).
destruct(YSr h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YBA x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdO x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1R x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya4 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Ycb s bs tx msg fence first target)in Query.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgB.Yd6 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Yf5 s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
assert(Away:forall q,List.In q inner ->Yaw X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size(or_introl O)). }
enough(RowsPost:G z/\ (forall child rec,YH child ->Ya5 s child rec ->YE0 s ->Ya5 z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr(Yqw x s ev rec eq_refl Live)
(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Map)At)En)). }
refine(Yiod input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys
cell dir floor packet stop owns D Sys(Yn _ _ _ _ _ _ Path Visit)U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query(ex_intro _ out(conj InitOut(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path Visit))))Nib Sp Pl Bounds Gap Space _(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx)
(YnB _ _ _ _ x s eq_refl Reads)_).
- intros b len[A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(Yiot en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X
cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End Qcg8.
Module Qcg9.
Import QbUE QbUi QbUh Qce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QOZ QbUC QbUD QiA QT Qag Qcc Qap QbU QaU Qbn QAK QpQ QQ QbS Qfb Qab QdT Qah Qao QJ QhC Qaa QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yiov {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yln x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YVT ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
(forall site f args x body ls rt v z,List.In f YVT ->lreach opcode h site x ->YN site f args ->P x ->Ya5 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya5 z ev rec) ->P h ->Ya5 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t/\Ya5 t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd L))Ev). }
refine(YEt opcode h(fun u=>P u/\Ya5 u ev rec)YNb YgKP M _ _ _ YgKQ r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(Yh7 x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(YgLA h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgKR h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgKP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(Yh7 x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgL9 x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(Y4s x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgKS f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qcg9.
Module QcgA.
Import QbUE Qcg9 QbUj QOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbUh QbUi QbHn QY QT Qvl QZ Qap Qh2 QaU QQ Qbb Qce Qao QJ QN SiteTracker Qaz Qbv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yiow {F}(h t:state 64 F)ev rec r lower kb bs(P:state 64 F->Prop):mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yln x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YVT ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,List.In f YgLC ->lreach opcode h site x ->YN site f args ->P x ->Ya5 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya5 z ev rec) ->P h ->Ya5 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t/\Ya5 t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(Yiov h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) \/Ya5 z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(Ywr guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(YgL8 x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QcgA.
Module QcgB.
Import QcgA QbUj Qce Qab QaI QaA Qcea.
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
Import QbgV QbN4 Qxl Qbgh QbTq QbTt QbUE QbTu QbN0 QEP Qar QT Qcc Qap QaD QaU QAK QQ Qa6 Qao QJ QhD QvA QN SiteTracker Qaz Qbv Qad.
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Import QoF Qms QcW5 Qceb QceZ QcZq Qlz Qar QcN Qcu Qdz QbF Qae Qad Qac Qaq.
Import QceV Qb4C Qwh QOZ.
Theorem Yiox(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r
cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in
let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t/\
(forall rec,Ya5 h ev rec ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall site f args x body ls rt v z,List.In f YgLC ->lreach opcode h site x ->YN site f args ->I x ->Ya5 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya5 z ev rec) ->Ya5 t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0T bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YMu dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->Yln x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f YVT ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(YgKT h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(Yiow h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof Pre as(Bundle&Rx&ReadX).
destruct Bundle as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yla x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(YMu dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yo;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);pose proof Bounds as(_&JBound&ArrBound&_);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(YimM x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _
Mx Gl D B Block(fun p len O=>Sub p len(or_introl O))AreaBound Bounds Rx). }
pose proof Bounds as(_&JBound&ArrBound&TxBound&FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yet8 x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) (w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)SafePrefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YMZ x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror SafePrefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(Ygni x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix Gl D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7n x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After Gl D B Early Rows).
++exact(YDw x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After Gl D B Block Rows).
Qed.
End QcgB.
Module QcgC.
Import Qar.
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
Import list.
Import QaA QgJ QbgV Qb6 QbHl QbHr QbHm QbHn QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QbNM Qh2 QaU Qor QFY QjX QrR QcJz QdE QQ Qa6 QgH Qbb Qfb Qaw Q2A Qxn Qab QaC QdT Qao QJ Qac QcKR Qby QiI QaI Qm3 QaR QN Qaq Qas SiteTracker QEL Qaz Qbv QFs QaQ Qae Qay Qad.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import QceV QceY Qlz QcZq QbP QceZ Qcea QcN Qcu Qdz QbF Qms Qwh Qb4C Qfo QGZ QGc QaI Qac.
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
Import Qjp Qar QT Quw Qvl Qap Qh2 QaD QdE QQ Qa6 Qab Qao QJ QcJh QhD QvA QcWd QN SiteTracker Qaz Qbv.
Import Q7i QcWZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Import QcWe.
Theorem Yioy(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache(sel owns:word 64->N->Prop)site args body ls rt v cell dir floor packet(stop:word 64):let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let Read:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->
(forall p len,sel p len ->owns p len) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->G x ->Read x ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(YiXM h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(YimR e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel
ltac:(lia)Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L
Order(Yej e bs tx msg fence first _ owns(proj1(proj1 Rc))Sub)Run Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(YnB _ _ _ _ x e eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End QcgC.
Module QcgD.
Import QcKY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm QfM Qan QbSD Qr8 QaD QkZ QcKh QcKl QcKj Qad QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO.
Theorem Yioz input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret
cell dir floor packet bytes(owns sel:word 64->N->Prop)hp old fresh warm:let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yax u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->YaC s ws item ->YgIO s ws ->YGt s bs tx msg fence first hp old fresh warm owns ->
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Yaw(read_segments bs tx msg((old++fresh)++warm))item ->Ye4 dir(w2n arr+128) (w2n tx)sel s ->YfM sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->G s ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early((_&Cat) &Links)Run Time.
pose proof Live as(h&Ptr&_&_&Min&WC).
set(tables:=(old++fresh)++warm)in*.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Group:Yc1 s hp(YS bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size(Sub b len O)Seg). }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yo in H0,H;rewrite H in H0;injection H0 as<-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/
(Yen s hp dir parts records zones b len \/YZ ix b len)).
assert(Clear:Yaw X item).
{ intros b len x size[R|R]Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len(proj1(Areas b len R))x size Seg). }
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyY input ctxt s0 fuel sys Ycq s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick&Lo&Hi);specialize(Sizes b len Pick);lia. }
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(Ycw s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi24 input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&AwayPost&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygg s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(Ycq,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5L ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9G.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(Ycq,s)(proj1 Ms)AtKey _ _ Run). }
destruct(Yhw Ycq s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:forall b len a,X b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
assert(Cells:forall a,Yh8 bs tx msg tables a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold Yf5L;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold Yf5L;cbn;tauto).
split.
- split.
+refine(YieQ s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+refine(Yidr s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm(w2n tx)parts records zones ix Ms Cat Lay Cold Top(proj1 Span) (Names _ _) (Names _ _)Dom Byte Frozen _).
*unfold Yf5L;cbn;tauto.
*unfold Yf5L;cbn;tauto.
*intros b len Pick a C;exact(Frame b len a(or_intror Pick)C).
- exact(YiPr s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top(proj1 Span)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QcgD.
Module QcgE.
Import QaU Qao.
Import List.
Import Qad QbF QiG.
Import ListNotations.
Import Qaq QJ Qbn Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import Parameters.
Import QaA QbMa QbMb Qb8e Qb8d Qar QY QZ Qa9 Qceh QcN QaI QaR Qas Qae Qbq QaW Qcp Qcu QeQ Qb9 QXe.
Import QnK Q9Q QceZ.
Theorem Yip0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result(owns:word 64->N->Prop):let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->Ygz s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgnV s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yib s en h r Entry Row)Q)). }
destruct(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live&Links).
apply(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(Yimd en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key(n2w 1)ret owns
Sub Me Live(or_introl SlotE) (YfxL en owns tab key TargetE)T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(Yf3u en fin bs tx msg fence first owns true YaF
tab key(n2w 1)ret(proj1 Live)B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)SlotE Me T Key V(or_introl TargetE)Body).
Qed.
End QcgE.
Module QcgF.
Import QcZq Qlz QbP Qa2 Qg2 Qxl QhH Qfo QaQ QcV5 Qdo QQZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgJ QbNC QGo Qjp QhH QbZ9 Qxl Q9Q QbN0 QbEl Qty QbEj QT QBQ QU Qbc QdI FirstDirectRows Qvl Qr8 Qh2 QaD QQ Qa6 Qbb Qac QcKr QcKs QN Qaq SiteTracker Qaz Qbv QFs Qb9k Qae Qay.
Import Qb6 QiI QbgV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import QceV Qceq QceZ Qdz QcN Qcu.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbO bs tx log bo arr floor.
Theorem Yip1(c t:state 64 F)addr v:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->G c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\G mid/\(Ygz c bs addr ->Ygz mid bs addr) /\
(forall w item kb sel,88<=w2n w ->YbG c w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycf c w bs ->Ye4 dir(w2n arr+128) (w2n tx)sel c ->
(forall b len,sel b len ->owns b len) ->YbG mid w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycf mid w bs/\Ye4 dir(w2n arr+128) (w2n tx)sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YimM c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(K:Ya x1(strlit "k")(YE bs))by apply YaS.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn x1 tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ylk x1 mid 24 "k" tx(Yx q) (YE bs) (proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yx q)).
{ change(Yj(Yl en)tx 24=Word(Yx q));rewrite Entry;exact(proj2 Slot). }
pose proof(YimS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(Yimu en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yx q) (YE bs) (n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(YtB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:Yao c bs pl rows n bo arr tx log builder msg fence first)by exact(Yej c bs tx msg fence first _ owns(proj1(proj1 Inv))Sub).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Original))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(YhU z1 x1 bs addr eq_refl Kz)Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables&_).
pose proof Tables as(hp&os0&fs0&wa0&H&Al&Lim&_&_&_&_&_&Bsg&Tsg&_).
destruct(proj2 Iu bs tx Bsg Tsg)as(_&Fields&_).
destruct(Yi2Y x1 mid bs tx msg fence first owns
ltac:(apply Sub;left;left;left;auto)ltac:(apply Sub;left;right;auto)ltac:(apply Sub;right;auto)Mu Tables ltac:(apply Sub;left;apply active_key_region)
(Fields(Build_record_table 24 52 56 32)ltac:(cbn;tauto))Order K Mark)as(_&Hold&Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder(Y2T c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+refine(Yhe c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*apply U1;left;destruct Order;lia.
+destruct(Yf8P(YdZ 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mu H Al Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(Gx:globals x1=globals c)by exact G1.
refine(YMu dir tx(w2n arr+128)sel c mid M Read _(eq_trans Dom D1) (eq_trans Byte B1)_ _ _).
*intros h1 E;unfold Yo in E,H;rewrite Gx,E in H;injection H as<-;exists top;auto.
*transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(YbI _ _(@YmU F(strlit "bal_accounts")) (YdZ 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*transitivity(FLOOKUP(globals x1)(Yag false));[|now rewrite Gx].
exact(YbI _ _(@YmU F(Yag false)) (YdZ 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a(Inc b0 len O)Cell).
apply U1;right;unfold YB in Cell;lia.
Qed.
End Lookup.
End QcgF.
Module QcgG.
Import QbF QcV7 Qdo Qgl.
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
Import QGo Qjp QhH Qxl QbSX Q2F Q9Q Qbgk Qbgf QDN QbEl QbNO QT QU Qr8 QaJ Qaj QaD QQ Qa6 Qab Qai Q2M Qaf QJ QaV Qb8 Qac Qfm QcKd QcKe QcWI Qpf Qcn QaI QN Qaq Qas QG Qae Qb6 QiI QaA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcKY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm QfM Qan QbSD Qr8 QaD QkZ QcKh QcKl QcKj Qad QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO QcgD QcgE QcZq QceZ Qn0 Qa2 Qg2 Qb9k Qar.
Theorem Yip2 body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yi guestFn_get_storage_original \/body=YBs) ->reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->Ye4 dir(w2n arr+128) (w2n tx)sel c ->YfM sel c ->
(forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,Yl z=Yl u ->G u ->G z)by(intros u z;apply(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,reached YA sys(Yi guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\
evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached YA sys Ycq before/\evaluate(Ycq,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YZ2 _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfzl _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- exact(Frame c t E Init).
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(YhU c mark bs addr Entry Key)as Rk.
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1w c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaO _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1y input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next(Yip0 mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:Ye4 dir(w2n arr+128)(w2n tx)sel marked).
{ pose proof(proj1(proj1 Rm))as(hp&os&fs&wa&H&Al&Lim&_).
destruct(Yf8P(Yi guestFn_record_pre_state_read)mark marked hp(Some(panSem.Return val))ltac:(vm_compute;reflexivity)Mm H Al Lim Write Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel mark marked Mm(YnB _ _ _ _ c mark Entry Cover)_ Dom Byte _ _ _).
- intros h E;unfold Yo in E,H;rewrite H in E;injection E as<-;exists top;auto.
- exact(YbI _ _(@YmU HostMemory.HostMemory(strlit "bal_accounts")) (Yi guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- exact(YbI _ _(@YmU HostMemory.HostMemory(Yag false)) (Yi guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- intros b len O _ _ a Cell.
exact(proj2(Ygnu mark marked bs tx msg fence first addr val owns Mm Rk A Write(proj1(proj1 Rm))ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)ltac:(apply Sub;left;right;auto))b len a(Incl b len O)Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb&_&_&hq&old2&fresh2&warm2& (_&_&_&_&_&_&_&_&_&_&Bl2&Tr2&Wa2&G2&_) &Sep).
pose proof(proj1(proj1 Rb))as(hp&old&fresh&warm&Lay).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Bounds).
assert(Eo:old2=old).
{ apply(Yhx before hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yhx before hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yhx before hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
apply(Frame done_ t Exit).
refine(Yioz input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v
cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay(fun b len O=>Sub b len(or_introl O))_(YnB _ _ _ _ marked before Next Cov)_(fun b len O=>proj1(proj2(Bounds b len(Incl b len O))))Early Rb Read Time).
+intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
*destruct(proj1(Loc d size Seg));destruct Order;unfold YV;lia.
*exact(proj1(proj2(Loc d size Seg))).
*exact(proj2(proj2(Loc d size Seg))).
*destruct(Sep r In d size b len(or_intror Seg)Part);[right|left];assumption.
+intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End QcgG.
Module QcgH.
Import QbF QcV7 Qdo Qgl.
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
Import QGo Qjp QhH Qxl QbSX Q2F Q9Q Qbgk Qbgf QDN QbEl QbNO QT QU Qr8 QaJ Qaj QaD QQ Qa6 Qab Qai Q2M Qaf QJ QaV Qb8 Qac Qfm QcKd QcKe QcWI Qpf Qcn QaI QN Qaq Qas QG Qae Qb6 QiI QaA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcKY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm QfM Qan QbSD Qr8 QaD QkZ QcKh QcKl QcKj Qad QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO QcgD QcgE QcZq QceZ Qn0 Qa2 Qg2 Qb9k Qar.
Import QcgF QcgG Qdz SiteTracker Qbv.
Theorem Yip3 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in
let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->88<=w2n ws ->reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n ws<=w2n bs ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf c ws bs ->Yto bs tx msg item ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->
(forall b len,Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->Ye4 dir(w2n arr+128) (w2n tx)sel c ->YfM sel c ->
(forall b len,sel b len ->owns b len) ->G c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
destruct(Yip1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns
Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid&last&Path&Tail&Exit&Name&I&Keep&Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm&Pm&Rm).
apply(YtB bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(Yip2 YBs input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D(or_intror eq_refl)Sys(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Path))U P Work WS Cm Pm Loc Order(Keep Key)Name Sub Rm _ Incl ltac:(destruct Order;lia)I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q(proj1 Cm)L)as(-> & ->).
exact(Clear ws item(proj1 Cache)).
Qed.
End QcgH.
Module QcgI.
Import Qag QeE.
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
Import Q2F Q9Q Qb6 QbEl Qty QEP Qar QT QU Qr8 QaJ QaD Qa6 Qai QJ Qb8 Q7i Qfm QcWK Qpf QcWJ QhD QvA QN Qaq Qas QG Qaz Qbv Qae QcWo Qcbt QcJt QcJr QeN Qjp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbF QcV7 Qdo Qgl.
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
Import QGo Qjp QhH Qxl QbSX Q2F Q9Q Qbgk Qbgf QDN QbEl QbNO QT QU Qr8 QaJ Qaj QaD QQ Qa6 Qab Qai Q2M Qaf QJ QaV Qb8 Qac Qfm QcKd QcKe QcWI Qpf Qcn QaI QN Qaq Qas QG Qae Qb6 QiI QaA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcKY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ4 QcI QbNb Qb9G Qb92 QbSv Qcs Qag QRL Qav Qb8r QaJ Qaj QfX Qd6 QQ Qa6 Qab Qai Q2M Qao QJ Qb8 QcK6 QcKg Qcn Qaa Qbh QN Qaq Qas QG Qaz Qae Qfm QfM Qan QbSD Qr8 QaD QkZ QcKh QcKl QcKj Qad QIx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbP QdW Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QcZZ Qlz QcTn Qayc QcN Qcu Qev QbNo QcZs Qm4 QfO QcgD QcgE QcZq QceZ Qn0 Qa2 Qg2 Qb9k Qar.
Import QcgF QcgG Qdz SiteTracker Qbv.
Import QcgH Qcbu.
Theorem Yip4 body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v
cell dir floor packet stop(owns sel:word 64->N->Prop):let G:=fun u=>Ybs u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
let R:=Ye4 dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yi guestFn_get_storage_original \/
(body=Yfz/\w2n(YE bs)+64<=w2n log/\Yf9 c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yrj c t/\
G t/\R t/\
forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YB base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move&Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_&item&address&inner& (Place&Cache) &Loc&_&Clear&_).
assert(Safe:YfM sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q(proj1 Cache)Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> &_&_&Sk)].
+exact(Yip2 _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D(or_introl eq_refl)Sys At U P Work WS Cache Place Loc Order Key Addr Sub
Reads Safe Incl ltac:(lia)Reg Run Cut).
+exact(Yip3 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v
cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YMu dir tx(w2n arr+128)sel c t Mc Reads _ Dom Byte _ _ _).
+intros h H;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yhw body c t(w2n hp)v(proj1 Mc)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yar(strlit "bal_accounts")Yhr _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+refine(Yar(Yag false)Yhr _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia)Cell).
Qed.
End QcgI.
