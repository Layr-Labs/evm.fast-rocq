From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0009 ProofBatch0004 ProofBatch0010 ProofBatch0026 ProofBatch0041 ProofBatch0005 ProofBatch0008 ProofBatch0019 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.

Module QacW.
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
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg QacV QacU.
Theorem Yd9c input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8d copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8q input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz).
pose proof(Yd9b en post z child msg Me Ev Cells Link(Yn _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yj end_arm msg 168=Word(n2w 1))by(change(Yj(Yl end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yj;rewrite(Finish end_arm(Yn _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End QacW.

Module QacX.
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
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV.

Import QacE Qf8 QUx QAN QaG Qabu QacU QacC QacG.
Lemma Yd9d {F}(en s t:state 64 F)ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdS ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->
reached YaI en(Store a e)s ->YbRK a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRK in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd9V en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKg Y2L Yn3 dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRG a e Frame)as(i&Inside& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfn(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(Ydx s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YB3 _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Lemma Yd9e child msg:YdS child ->YH child ->w2n msg+176<=scratchStart ->
(forall i,List.In i[104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\
(forall i,List.In i[48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma Yd9f {F}(en:state 64 F)child msg:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->
forall initial p,Y0P p=true ->forall s r t,reached YaI en p s ->Ymt(child+n2w 112)%w initial s ->
evaluate(p,s)=(r,t) ->Ymt(child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure s t r(YP _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(Yd9e child msg Cells Fr Size)as(Msg&Frame).
unfold Ymt in*;rewrite(Yd9d en s t child msg(child+n2w 112)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma Yd9g {F}(en s t:state 64 F)child msg rv:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->
Ygb en(child+n2w 112)%w ->reached YaI en Yfz s ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->Yj t child 112=Yj s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:YdW YaI en(Ymt(child+n2w 112)%w(Yj s child 112))Yfz).
{ refine(Yyl _ _ _(YwX _ _)Y0P _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(Yd9f en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbqL en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Yd9h {F}(en s t:state 64 F)child msg:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->
reached YaI en Yn2 s ->evaluate(Yn2,s)=(None,t) ->Yj t child 112=Yj s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:YdW YaI en(Ymt(child+n2w 112)%w(Yj s child 112))Yn2).
{ refine(Yyl _ _ _(YwX _ _)Y0P _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(Yd9f en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QacX.

Module QacY.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq Qaam QIl Q63.
Theorem Yd9i {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->Yj s msg 152=Word tab ->YaU s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaU t bs tx msg fence first owns/\
forall a,YHb owns a ->memory t a=memory s a.
Proof.
intros M K Ev(D&Slot)MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yc1 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygk 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
set(row:=Build_record_table 152 20 24 4).
destruct(Yd4w setter_entry fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv Bs Tx Fam G(or_introl eq_refl)MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaU(Yl t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a[(b&len&O&Cell)|High];change(memory(Yl t)a=memory s a);rewrite Outer,EndFrame,Inner.
+exact(Keep b len a O Cell).
+exact(Yd5D setter_entry fin tab key(n2w 1)rv M eq_refl eq_refl eq_refl(Yd5E setter_entry bs tx msg fence first owns warm_fields row tab G(or_introl eq_refl)MsgSlot)SetCall a High).
Qed.
End QacY.

Module QacZ.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QaQ QcC Qqr Qlt QaB QhR Qc0 Qac8 QacY QIl QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qap Qac5 Qabv QVW.
Theorem Yd9j {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\forall a,YHb owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root Ykm copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8D c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YDN,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaU mid bs tx msg fence first owns).
{ refine(YHg copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya4 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8Y mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya4 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8Y mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd9i paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End QacZ.

Module Qaca.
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
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qac8 Qabz QacF QYN QSJ Qf8 QCr.
Theorem Yd9k input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\YaU post bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory post a=memory warmed a) /\
(forall a,YNC start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd9P input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.

Theorem Yd9l input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\YaU post bs tx msg fence first owns/\forall a,Ykt dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(Yd9k input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first
D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End Qaca.

Module Qacb.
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
Import QgK QFb Qsm QiL QYc QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg QacV QacU QiW QIl QaF QacX QacZ Qaca QOg QSJ Qbc.
Theorem Yd9m input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 112)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136/\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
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
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd9g en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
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
pose proof(Yd9h en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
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
End Qacb.

Module Qacc.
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
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb.
Theorem Yd9n input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
Ygb en(child+n2w 112)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended child 112=panSem.Word msg/\Yj ended msg 136=Yj en msg 136/\(Yj ended msg 168=panSem.Word(n2w 1) \/Yj ended msg 104=Yj en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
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
destruct(Yd9m input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(Yd9c input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)child 112=panSem.Word msg/\Yj(Yl ended)msg 136=Yj en msg 136/\(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/Yj(Yl ended)msg 104=Yj en msg 104));rewrite Final,Exit,Z;change(Yj z child 112=panSem.Word msg/\Yj z msg 136=Yj en msg 136/\(Yj z msg 168=panSem.Word(n2w 1) \/Yj z msg 104=Yj en msg 104)).
all:rewrite Child,Flag;split;[unfold Yj;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yj;apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yj;rewrite Same;[apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Qacc.

Module Qacd.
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
End Qacd.

Module QVa.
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
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QgN QI2 QcZ Qab QMH QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qe3 Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QCW QSH QA4 QPK QaYS QacJ Qg7 Qch QgH Qaa Qad Qbi Qae QAn QaA Qbh QwM QbE QaF.
Theorem Yd9o input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwn start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWn op z ret Run)as Tick;pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd9D op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&Gap& (Room&_) &_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);split;[exact R|split;lia].
Qed.

Theorem Yd9p input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(Ykz "frame_start")Ycg u prepared s ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
globals u=globals s/\YcV u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbdY start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9o input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMw en s(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfH _ _ _ _ _ Path)as(last&E&Data).
destruct(YTO s last rec(YP _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd4q s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold Yo in*;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(YbD _ _ _ _(YR6 _ _ _ _ _ Path _ _(reached_root prepared s))).
- exact(Qbh.reached_byte_order _ _ _ _(YR6 _ _ _ _ _ Path _ _(reached_root prepared s))).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia.
Qed.
End QVa.

Module Qiy.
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
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF Qt7 QqN Qaj Qam Qcy QwJ QqR QbI QcP QDY QnV QjH QgN QI2 QcZ Qab QMH QhR QPY QaAA QjD Qax Qbl QaP Qbx Qmp QaAB Qf8 Q0D QUx Qow QAN Qrq QtT QI3 QI9 QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qav QaAc Qkw Qwe QqE Qai QbH Qa5u Qda Qdy QcD QacI QbZ QaO QyC QNE QaM Qb7 QaB Qe6 QaN QSH QA4 QPK QaYS QacJ Qg7 Qch Qaa Qad Qbi Qae QAn QaA Qbh QwM QbE QaF Qfc QaK QVa Qap QCW Qe3 QZ Qgp QgH.
Theorem Yd9q input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YF s child/\YH child/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9A start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwn start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWn op z ret Run)as Tick;pose proof(Y3l start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQH op)by(exists fp,sp;auto 7).
destruct(YbQI op z ret(YP _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
destruct(Yd9D op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&Ret' &Ev' &Rc&Gap&_&_&Low&_).
rewrite Ret in Ret';injection Ret' as<-.
exists c,rec;unfold YF;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.

Theorem YV6 input ctxt s0 k lower u child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg u ->lower<=clock u ->YF u child ->
exists rec,YH child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbdX start u C Site)as(post&z&T&Ready&Store&Eq&_).
destruct(YbdY start post C Ready)as(x&en&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Yd9q input ctxt s0 k lower en D U P At ltac:(lia))as(c&rec&E&Fr&R&Low&Gap).
destruct(Ybj _ _ _ _ Store)as(_&G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(YMw en post(YP _ _ C _ _ At)Run)as Keys.
unfold YF in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as<-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qiy.

Module Qace.
Import QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL QjP Qacd Qiy QgH Qb7 QVa Qap QaF Qch.
Theorem Yd9r {F}(prior post u:state 64 F)child msg rec:
code post=Yi ->globals u=globals post ->YH child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->
caller_path(Ykz "frame_start")Ycg u prepared post ->
dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path(Link&Flag&Code).
rewrite G in Cur;destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->Yj u msg i=Yj post msg i).
{ intros i I;unfold Yj;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(K:Yj u child 112=Yj post child 112).
{ unfold Yj;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End Qace.

Module Qacf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import QT QN QU QaZ Qak Qaw QdG QGw Qag QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd9s:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match YuK with If g _ _=>g|_=>Const(n2w 0)end.
Lemma Yd9t {F}(s:state 64 F):
FLOOKUP(locals s)(strlit "a")=Some YI1 ->
evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold Yh;cbn[guestFn_u256_is_zero body].
lazymatch goal with|-evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.

rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem Yd9u {F}(s:state 64 F):
code s=Yi ->eval s transfer_guard=Some(ValWord(n2w 1)) ->
eval s Yd9s=Some YI1 ->
exists t,evaluate(YuK,s)=((if clock s=?0 then Some TimeOut else None),t) /\
Yy t=Yy s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn[YuK prologue Yh guestFn_frame_prologue body evaluate_body].
change(eval s _)with(eval s transfer_guard);rewrite G;cbn[word_cmp ValWord].
rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];unfold Yd9s,increment in V;rewrite V.
assert(Shape:bool_decide(Comb[One;One;One;One]=shape_of YI1)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn[evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn[option.OPTION_BIND].
unfold lookup_code;cbn[code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn[option.OPTION_BIND].
lazymatch goal with|-context[if ?test then Some(Yh guestFn_u256_is_zero,_)else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yh guestFn_u256_is_zero,?en)]=>rewrite(Yd9t en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn[ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End Qacf.

Module Qj3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qacf QT QN QU QaZ Qak Qaw QdG QGw Qag QaP Qdh QaRJ QQ QY QaRI Qgu Qgp Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yiw {F}(s:state 64 F)msg:=
exists flag,Yj s msg 136=panSem.Word flag/\
(flag=n2w 0 \/mem_load(Comb[One;One;One;One]) (msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some YI1).
Lemma Yd9v {F}(s:state 64 F)msg:
code s=Yi ->memaddrs s(msg+n2w 136)%w ->Yiw s msg ->
exists r t,evaluate(YuK,YCK s msg)=(r,t) /\
(r=None \/r=Some TimeOut) /\Yy t=Yy s.
Proof.
intros C D(flag&Cell&Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(YCK s msg);split;[exact(Yayp s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=YCK s msg).
pose proof(YKW st _ _ flag(Ybd st(strlit "msg")msg(n2w 136)eq_refl)D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with
|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st Yd9s=Some YI1).
{ unfold Yd9s;cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(Yd9u st C G V)as(t&E&Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem Yd9w {F}(s t:state 64 F)ev msg r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 112=panSem.Word msg ->Yiw s msg ->r<>Some Error ->
evaluate(prologue,s)=(r,t) ->
(r=Some TimeOut/\Yy t=Yy s) \/exists mid last,evaluate(YuK,YCK s msg)=(None,mid) /\
Ya mid(strlit "msg")msg/\Yy mid=Yy s/\
evaluate(Ykh,mid)=(r,last) /\Yy t=Yy last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(Yays s t ev msg r Ev Ptr E Good)as(D&T).
destruct(Yd9v s msg C T Quiet)as(out&mid&Prefix&Choice&Same).
pose proof(YWs s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold Yba,Yfn in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq YuK Ykh,YCK s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as<- <-;auto].
destruct(evaluate(Ykh,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(Ybk(strlit "msg")YuK eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem Yd9x {F}(s t:state 64 F)ev msg addr r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->
Yiw s msg ->Yj s msg 104=panSem.Word addr ->(addr=n2w 0 \/Ycad s addr) ->
r<>Some Error ->evaluate(prologue,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(Yd9w s t ev msg r(proj1 M)Ev Ptr Quiet Good Run)
as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:Yj mid msg 104=panSem.Word addr)by(unfold Yj;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(Ycab mid last msg r Msg Ca Dispatch).
- apply(Ycah mid last msg addr r(YQ _ _ _ _ Prefix M)Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End Qj3.

Module Qacg.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba.
Lemma Yd9y {F} (s t:state 64 F)msg r:
Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->
evaluate(Ykh,s)=(r,t) ->Yy t=Yy s/\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as<- <-;auto. }
pose proof(YKW s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run
|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as<- <-;auto.
Qed.
Import QzB Qxi QeZ.
Theorem Yd9z {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yi/\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yy before=Yy z/\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yi/\evaluate(Y0d,handler)=(None,before))) /\
evaluate(Y39,before)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[exact Run|split;[reflexivity|unfold set_kvar;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0d in B2 end.
destruct(evaluate(Y0d,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yio Y0d eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Lemma YdA0 {F}(s t:state 64 F)ret:Ya s(strlit "done")(n2w 0) ->
evaluate(Y39,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros Done E;cbv[Y39 Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;
cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _<-;reflexivity.
Qed.
End Qacg.

Module Qach.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ QaRJ Qmk QY6 Qa2f Qacg.
Lemma YdA1 {F}(s t:state 64 F)tag err:code s=Yi ->
evaluate(Yh guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv[Yh guestFn_precompile_index panLang.body]in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,YaUm in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaPj,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as ->_;exact(YbNa(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(YbNa x eq_refl tag err _ Call)end.
Qed.
Definition YdA2(r:option(result 64)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma YdA3 {F} (s t:state 64 F)addr r:
mapped s ->Ya s(strlit "ca")addr ->Ycad s addr ->
evaluate(Ycac,s)=(r,t) ->YdA2 r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycac Ykh prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSZ in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
destruct(clock s=?0)in E;[injection E as<- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
destruct out as[res|];[destruct res|];try solve[injection E as<- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as<- _;exact Logic.I.
- exfalso;eapply YdA1;[exact(proj1 M:code entry=Yi)|exact Run].
Qed.
End Qach.

Module Qaci.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ Qach QaRJ Qacg Qj3.
Definition YdA4(r:option(result 64)):=match r with
|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma YdA5 {F} (s t:state 64 F)msg addr r:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->
Ycad s addr ->evaluate(Ykh,s)=(r,t) ->YdA4 r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ destruct(proj2(Yd9y s t msg r Msg Ca E))as[->| ->];exact Logic.I||reflexivity. }
pose proof(Ybd s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as<- _;exact Logic.I. }
pose proof(YKW s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycaf in E;rewrite(evaluate_eqn(Seq a Ycaf))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycac in E end.
destruct(evaluate(Ycac,entry))as[o u]eqn:P in E.
pose proof(YdA3 entry u addr o M eq_refl Miss P)as Choice.
destruct o as[res|].
- injection E as<- _;destruct res;exact Logic.I||contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn Ycaf)in E;cbn[Ycaf Ykh prologue Yh guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;reflexivity||exact Logic.I.
Qed.
Definition YdA6 {F}(s:state 64 F)msg:=
Yiw s msg/\exists addr,Yj s msg 104=panSem.Word addr/\(addr=n2w 0 \/Ycad s addr).


Theorem YdA7 {F}(s t:state 64 F)child msg addr ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=panSem.Word msg ->
Yiw s msg ->Yj s msg 104=panSem.Word addr ->(addr=n2w 0 \/Ycad s addr) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(Yd9z s t ret(proj1 M)Run)as(en&z&before&last&Frame&Ce&Path&Tail&End).
assert(Data:Yy en=Yy s)by exact(f_equal(@Yy F)Frame).
assert(Map:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:Yj en child 112=panSem.Word msg)by(change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:Yiw en msg)by(change(Yiw(Yl en)msg);rewrite Frame;exact Quiet).
assert(Ca:Yj en msg 104=panSem.Word addr)by(change(Yj(Yl en)msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->Yy z=Yy s/\YdA4 r).
{ intros r Good Body;destruct(Yd9w en z child msg r Ce V P Q Good Body)
as[(-> &Pure)|(mid&out&Pre&Msg&Pure&Dispatch&Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(YQ _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:Yj mid msg 104=panSem.Word addr)by(unfold Yj;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+destruct(Yd9y mid out msg r Msg Z Dispatch)as(Keep&Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I||reflexivity].
+assert(MissMid:Ycad mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(Ycah mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(YdA5 mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v&B&Same&Done)|(err&handler&B&_)].
- destruct(H(Some(panSem.Return v))ltac:(discriminate)B)as(Pure&Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(YdA0 before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _(proj2(H(Some(Exception(strlit "EvmErr")err))ltac:(discriminate)B))).
Qed.
End Qaci.

Module Qgy.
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

Definition YdA8:=map strlit["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)YdA8=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YnI {F}(s t:state 64 F)ev rec err rv keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)keys=true ->
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeC ev rec a ->memory t a=memory s a).
Proof.
intros Checked M[empty Empty]Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _ M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(YbG k _(Ybx k 5)Ymy(Checked k H)s t _(proj1 M)Run).
- exact(YayC s t ev rec empty err reg spill spent rv(proj1 M)Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k YdA8 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeC ev rec a ->memory t a=memory s a).
Proof. exact(YnI s t ev rec err rv YdA8 handler_table_keys). Qed.
Import QaAJ QaRJ QaJ Qa5B QaRI Qeh QdG.
Lemma YdA9 {F}(s entry z:state 64 F)child r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YjL s child ->
Yl entry=Yl s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->Yy z=Yy s.
Proof.
intros M Ev(msg&addr&Ptr&Transfer&Code&Miss)Eq Good Body.
pose proof(f_equal(@Yy F)Eq)as Mem;change(Yy entry=Yy s)in Mem.
assert(G:globals entry=globals s)by exact(f_equal snd Mem).
assert(MemEq:memory entry=memory s)by exact(f_equal fst Mem).
assert(V:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Ev).
assert(P:Yj entry child 112=panSem.Word msg)by(unfold Yj;rewrite MemEq;exact Ptr).
destruct(Yays entry z child msg r V P Body Good)as(D&A).
assert(T:Yj entry msg 136=panSem.Word(n2w 0))by(unfold Yj;rewrite MemEq;exact Transfer).
destruct(Yayq entry z child msg r V D P A T Body)as(last&Dispatch&End).
assert(Z:Yj(YCK entry msg)msg 104=panSem.Word addr)by(change(memory entry(msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(YCK entry msg))by(change(mapped(Yl entry));rewrite Eq;exact M).
assert(Last:Yy last=Yy(YCK entry msg)).
{ destruct Miss as[->|[Miss|Flag]].
- exact(Ycab(YCK entry msg)last msg r eq_refl Z Dispatch).
- apply(Ycao(YCK entry msg)last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(Ycao(YCK entry msg)last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold Yj in*;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.

Theorem YdAA {F}(s t:state 64 F)child rec ret keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)keys=true ->
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->
w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeC child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\
forall a,YeC child rec a ->memory before a=memory s a).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdA9 s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(YdA9 s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:Ybh st)by(unfold Ybh in*;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YnI st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys&Keep).
destruct(YKF st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
pose proof(f_equal(@Yy F)Res)as Before;change(Yy before=Yy u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R&K&W);destruct(YJD _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_&Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.

Theorem YdAB {F}(s t:state 64 F)child rec ret:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->
w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k YdA8 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeC child rec a ->memory t a=memory s a).
Proof. exact(YdAA s t child rec ret YdA8 handler_table_keys). Qed.

Theorem YdAC {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjL s child ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YcV t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(YdAB s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd4q s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
- unfold Yo;rewrite Keys by(cbn;tauto);exact Hp.
- lia.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Hi;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qgy.

Module QYo.
Import QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs QKg Q8W Qks.

Import QVa QjP QbF Qgy Qiy Qeh Qbo QZ Qb7 QaL QzB Qgp QbI Qa8 QaF.
Theorem YdAD input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycg s ->lower<=clock s ->YF s child ->
YcV s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ycg,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached Ycg s(Yh guestFn_frame_start)en/\Yl en=Yl s/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Ycg s driver head/\Yl head=Yl mid/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
(YjL s child ->YcV head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YV6 input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaD start_call Yu8 s t _ eq_refl Run)as(next&Call&Tail).
destruct(Yc1 s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Ycg s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycg s Yu8 next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc1 next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycg s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(YcV(Yl head)bs pl rows n bo arr tx log builder msg fence first);change(Yl head)with(Yl next);rewrite End.
assert(Empty:Ybh en)by(exact(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
exact(YdAC en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End QYo.

Module Qlu.
Import QSH QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL Qacd Qiy Qace QVa Qb7 QjP Q8d Qeh QYo QaH Qbn Qf4 Qap QnO Qd3 QbZ QbF Qdh Qbp Qah QaF.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YcV s bs pl rows n bo arr tx log builder msg fence first ->
Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->YcV t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(Yap k helpers _(Ymy,s)(proj1 M)_ _ _ Run);
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(YBY s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold Yo;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:YeC ev rec a).
{ change(w2n Yz)with scratchStart in Hi;destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(Yd0d s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End Qlu.

Module Qkr.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8.
Lemma YdAE {F}(s t:state 64 F)ev base sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Yba(strlit "ev")8)=Some(ValWord base) ->
Ya s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(YbU8,s)=(Some(panSem.Return ret),t) ->
forall a,Ylw(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=YbUA s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(YLh push_address(Var Local(strlit "v"))s u None _ 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as(G&Write).
destruct(Ybj _ _ _ _ Put)as(Loc&_).
assert(SpU:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Inc&End).
destruct(YbH u z _ _ _ _(Ydx u _ ev 16 EvU)
(QU.Ybd u _ sp(n2w 1)SpU)Inc)as(_&_&Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem YYb {F}(s t:state 64 F)ev base capacity sp ret:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
forall a,Ylw(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp(Some(panSem.Return ret)) (YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u capacity(Some(panSem.Return ret)) (YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
assert(LoadedValue:eval y(Yba(strlit "ev")8)=Some(ValWord base)).
{ apply(YeI y ev 8 base Ev);[apply(Ycf s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(YdAE y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qkr.

Module Qhz.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ.


Lemma Yp5 ev i a:YH ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L&H&_)I Low E;apply(f_equal w2n)in E;rewrite Yq in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))YlS=true.
Proof. vm_compute;reflexivity. Qed.
End Qhz.

Module Qacj.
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
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qbm Qat.
Lemma YdAF {F}(root:prog 64)(start s:state 64 F)op:
Ya s(strlit "op")op ->forall p depth leaf,Ygc op p=Some(depth,Some leaf) ->
reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[Ygc]in R;try discriminate R.
- destruct(YaEP p1 p2)eqn:Cut;[injection R as _<-;exact At|].
destruct(Ygc op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+injection R as _<-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+destruct(Ygc op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(Yk4 _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(YaEN _ _ _ s Arg Test)as Guard;destruct b.
+destruct(Ygc op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 1)Guard)].
+destruct(Ygc op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 0)Guard)].
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End Qacj.

Module QeF.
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
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2 Qacj Qam Qbm.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP Yi f with Some(_,(body,_))=>Yef(effect_function boundary n)body|None=>false end end.
Definition Yws boundary fuel op:=match Ygc op dispatcher with
|Some(_,Some p)=>Yef(effect_function boundary fuel)p|_=>false end.
Local Opaque Yi guestAst dispatcher arithmetic_reader arithmetic_read_only YeR evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcE root start P site f args.
Hypothesis M:mapped start.
Lemma YoW fuel:forall site f args,effect_function boundary fuel f=true ->YN site f args ->YcE root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(Yup root start P transfer _ IH M b Check _ r t Inside(transfer x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Px)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YdAG fuel op s t r:
Yws boundary fuel op=true ->Ya s(strlit "op")op ->reached root start dispatcher s ->P s ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(YdAF root start s op Arg dispatcher j p R At)as Site.
destruct(Yk4 _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
apply(Yup root start P transfer _(YoW fuel)M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End opcode_effects.
End QeF.

Module Qeo.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf.
Definition YcH f:=Ydr Y7C f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "stack_push").
Definition YdAH {F}(s:state 64 F)ev:=exists base sp cap fp top,
Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\w2n sp<=w2n cap/\0<w2n cap<=1024/\
scratchStart<=w2n base/\w2n base+32*w2n cap<dimword 64/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top.
Lemma YCU {F}(s:state 64 F)args b ls rt:
code s=Yi ->QJ.entry_call s(strlit "stack_push")args b ls rt ->
b=Yh guestFn_stack_push/\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs&_&L&_).
assert(D:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Yg9)],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool eqn:Accept in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(YIP v(eq_sym Shape))as(a&b&c&d& ->).
intros val V;injection V as<-;reflexivity.
Qed.
End Qeo.

Module Qkf.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE.
Definition YdAI:=List.map strlit["ev";"cur_cont";"evm_empty"].




Local Opaque dispatcher evaluate Yi.
End Qkf.

Module QGi.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD.
Import Parameters.
Import QaF Qhz QRl QPs QpC.
Definition YdAJ {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma YdAK {F}(s t:state 64 F)ev ns sp cap:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(YbUD,s)=(None,t) ->YdAJ s t/\YF t ev/\Yj t ev 8=panSem.Word ns/\locals t=locals s/\Yj t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya4 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Base&Size).
destruct(Qgv.copy_call_range s u(Var Local(strlit "ns")) (Yba(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUF _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)Fit Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAF YbUC eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbH _ _ _ _ _ _(Ydx u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybj _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybj _ _ _ _ Size)as(Lt&Gt).
split;[intros a Small;rewrite Z,B by(apply Yp5;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Ydn in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YdAL {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(YbUH,s)=(None,t) ->YdAJ s t/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yj t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUF _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyT bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yp4 bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YdAK x z ev ns sp capacity Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcQ;cbn[locals set_locals];rewrite Loc;apply YbUJ|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QGi.

Module QBl.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD.
Import Parameters.
Import QaF Qhz QRl QPs QpC QVu QGi QI8 Qkr QcK QdB Qah QbX.
Lemma YdAM {F} (s t:state 64 F)ev sp cap fp top:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(YbUP,s)=(None,t) ->YdAJ s t/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*Yy9 cap<=w2n top/\Yj t ev 232=panSem.Word(n2w(Yy9 cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUP evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUO YbUH,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUO YbUH,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya4 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUQ x y size eq_refl Fit Clamp)as Y.
set(n:=Yy9 cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yy9;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yy9;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(YdAL y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yy9;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUJ|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YdAN {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdAJ s t/\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yy9 cap)) /\scratchStart<=w2n base/\w2n base+32*Yy9 cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUT YbUU,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUT,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUV y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yio YbUP eq_refl y v _ R). }
rename Body into After.
destruct(YdAM y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbUV y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUW mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YQ _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Yba(strlit "ev")8)=Some(ValWord ns))by(apply(YeI mid ev 8 ns Em);[apply(Ycf mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(YdAE mid v ev ns sp ret Em Read Sm ltac:(unfold Yy9 in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(Yp5 ev 16 a Fr ltac:(lia)ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(Yy9 cap):word 64)=Yy9 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yy9;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbUS mid v ev ns sp(n2w(Yy9 cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yy9;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem YdAO {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdAJ s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(YdAN s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End QBl.

Module Qd4.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qag Qgl QVu QIu QGi QBl QpC QPs QI8 QaG QaK Qbn Qc0.
Definition Ygq {F}(s:state 64 F)ev:=exists base sp cap fp top,
Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\
w2n sp<=w2n cap/\0<w2n cap<=1024/\scratchStart<=w2n base/\w2n base+32*w2n cap<=w2n ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n ev.
Lemma YdAP {F}(s:state 64 F)ev:Ygq s ev ->YdAH s ev.
Proof.
intros(b&h&cap&fp&top&B&H&C&Size&Limit&Floor&Gap&T&Fp&Low&Order&_).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma YdAQ {F}(s t:state 64 F)ev:Yy t=Yy s ->Ygq s ev ->Ygq t ev.
Proof.
intros E(b&h&cap&fp&top&Facts);exists b,h,cap,fp,top;unfold Yj in*;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma YdAR {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Ygq t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUT YbUU,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(YbUe y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YbUS y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(YbUW y v sp _(proj1 K)ltac:(lia)Body))as(Gl&New&Capacity&Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold Yj in*;rewrite Mem,Globals,Gl.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End Qd4.

Module QRR.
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
Import asm.
Import panLang.
Import Qak QaK QmT Qye Qbe Qdh Qpk QZ QaG Qh0 Qat QaE Qcm Qb4 Qc4.
Import lemmas.
Import Qbf Qqn QaP QbL QaD Qc7.
Definition YdAS(r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition YdAT(p:prog 64):=forall F(s:state 64 F),
code s=Yi ->eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->
let '(r,t):=evaluate(p,s)in YdAS r/\Yl t=Yl s.
Local Opaque Yi evaluate.
Lemma YdAU:YdAT(Yh guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[Yh guestFn_stack_pop body evaluate_body].
lazymatch goal with|-context[eval s ?e]=>change(eval s e)with(eval s(Yba(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I||reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with|-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];split;exact I||reflexivity.
Qed.
Definition YdAV(p:prog 64):=match p with DecCall _ _ f[]_=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma YdAW p:YdAV p=true ->YdAT p.
Proof.
unfold YdAV;destruct p;try(intro Bad;discriminate Bad).
lazymatch goal with|-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yh guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(YdAU F en C Empty)as Out.
destruct(evaluate(Yh guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _)_=>
match FLOOKUP Yi f with Some(_,(b,_))=>YdAV b|_=>false end|_=>false end.
Lemma YdAX p:pop_leaf p=true ->YdAT p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _*option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve[intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP Yi ?fn]=>destruct(FLOOKUP Yi fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(YdAW b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition YdAY op:=match Ygc op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem YdAZ {F}(s t:state 64 F)op r:
YdAY op=true ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
YdAS r/\Yl t=Yl s.
Proof.
intros Check Arg C Empty Run;unfold YdAY in Check;destruct(Ygc op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(Yk4 _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
pose proof(YdAX p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End QRR.

Module QiV.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag.
Definition Y2M:=Y7C++List.map strlit["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YdAI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YA3 f:YcH f=true ->List.In f Y2M.
Proof.
unfold YcH,Y2M;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(Ymc _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End QiV.

Module Qj7.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qag Qgl QVu QIu QGi QBl QpC QPs QI8 QaG QaK Qbn Qc0.
Import lemmas.
Import Qd4 Qa6 QRR QbU QkF Qah QiV Qe2.
Lemma YdAa {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Ygq t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+exact(YdAR s t ev base sp cap fp top rv M Fr Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(proj2(YdAN s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)Top)as(ns&Ptr&Height&Cap&Low' &Span&Lo' &Hi' &Order').
exists ns,(sp+n2w 1)%w,(n2w(Yy9 cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold Yy9;change(dimword 64)with 18446744073709551616;lia).
unfold Yy9 in*;repeat first[assumption|split|lia].
*destruct(YbUZ s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base&sp&cap&fp&top&_&S&C&Size&Limit&_).
destruct(YO3 s t ev sp cap ex M Fr Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
exact(YdAQ s t ev Eq Live).
Qed.
Lemma YdAb {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->Ygq t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
assert(Read:eval s(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI s ev 16 sp Ev);[apply(Ycf s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(YdAU F s(proj1 M)Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite<-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(YEq s t ev sp rv Ev Read Run)as(Gl&Height&Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold Yj;rewrite Rest;[exact B|intro E;apply Ydn in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold Yj;rewrite Rest;[exact C|intro E;apply Ydn in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(YdAQ s t ev(YOG s t tag ex(proj1 M)Run)Live).
Qed.
End Qj7.

Module QkW.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag QiV Qd4 Qa6.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)Y7C)(List.map strlit["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdAc {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->Ygq s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Ygq t ev.
Proof.
intros Name M Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Enter Run.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y5y ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydn in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YBA p en ev _ _ _(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(Ybx k 5 f((proj1(forallb_forall _ _))Q f(Ymc _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QkW.

Module Qyl.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag.
Example prelude_active_pointers:keeps_key(strlit "ev")YmA Yge=true/\keeps_key(strlit "cur_cont")YmA Yge=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QJ Qwg.
Lemma YdAd {F} fn args p(s t:state 64 F)out vs pc ls sh value u:
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->
evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Call _ _ _))in Run|- *;cbn[evaluate_body]in Run|- *;rewrite A,L in Run|- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run|- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End Qyl.

Module Qnf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv.
Open Scope N_scope.
 
Definition YdAe(e:exp 64):bool:=match e with
|panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true
|_=>false end.
Lemma YdAf {F}(s:state 64 F)e v:YdAe e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YdAe];intros S E;try discriminate S;cbn[eval]in E.
- injection E as<-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn[ValWord mem_load mem_load_f]in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as<-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];
injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];
injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;
destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
Qed.
Definition Yjn(e:exp 64):option(word 64):=match e with
|Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev")then Some k else None
|_=>None end.


Lemma YdAg {F}(s:state 64 F)e k ev dst:Yjn e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn[Yjn]in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as<-.
rewrite(YcLk s _ _ w G)in E;injection E as<-;rewrite n2w_w2n;reflexivity.
Qed.
 


Section Sites.
Context {F:Type}.
 


 


End Sites.
End Qnf.

Module Qack.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbu.
Open Scope N_scope.
 
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma YdAh sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
|Dec v sh _ b=>(v,sh)::body_decls b
|DecCall v sh _ _ b=>(v,sh)::body_decls b
|Seq a b|If _ a b=>body_decls a++body_decls b
|While _ b=>body_decls b
|Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
|_=>[]end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition YdAi:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition YdAj(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))YdAi).
Definition YdAk(v:varname)(sh:shape):bool:=negb(YdAj v) ||is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with
|Dec v sh _ b=>YdAk v sh&&decls_ok b
|DecCall v sh _ _ b=>YdAk v sh&&decls_ok b
|Seq a b|If _ a b=>decls_ok a&&decls_ok b
|While _ b=>decls_ok b
|Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h
|_=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_ok(fst(snd(snd d))) &&forallb(fun ps=>YdAk(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdAl v sh:YdAk v sh=true ->YdAj v=true ->sh=One.
Proof. unfold YdAk;intros D W;rewrite W in D;cbn in D;exact(YdAh _ D). Qed.
Lemma guest_table_in f d:FLOOKUP Yi f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold Yi at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma YdAm f d:FLOOKUP Yi f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
 
Definition wl_map(m:fmap varname(v 64)):=forall x v,YdAj x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma YdAn:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma YdAo m x v:wl_map m ->(YdAj x=true ->shape_of v=One) ->wl_map(m|+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as<-;exact(S N)|exact(W y w N L)].
Qed.
Lemma YdAp m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m|+ (x,v)).
Proof. intros W L S;apply(YdAo m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma YdAq m x o:wl_map m ->(forall v,o=Some v ->YdAj x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn[res_var].
- exact(YdAo m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w/\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64))x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn[MAP ZIP]in I;destruct I as[E|I];[injection E as<- <-;left;cbn in*;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma YdAr {F}(s:state 64 F)f vs b ls rt:code s=Yi ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls/\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
pose proof(YdAm f _ T)as Ok;unfold function_ok in Ok;cbn[fst snd]in Ok.
apply Bool.andb_true_iff in Ok as(Body&Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(YdAl _ _(Params _ In_)N).
Qed.
Local Opaque evaluate Yi.
Lemma YdAs {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn[decls_ok]in Q;repeat match type of Q with(_&&_)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);exact(proj2(YdAr _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact YdAn|
(unfold word_locals;cbn[set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];
apply YdAo;[exact W|intros;reflexivity])].
Lemma YdAt {F}(x:prog 64*state 64 F):code(snd x)=Yi ->decls_ok(fst x)=true ->word_locals(snd x) ->
forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(YL9 _ _ _ _ Step)
(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(YdAs _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact W.
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(D&_).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(YdAo(locals st)x val W);intros N;rewrite<-S;exact(YdAl _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(YdAq(locals u)x _ Du);intros w L N;exact(W x w N L).
-   destruct(eval st e)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YdAp _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as<- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YdAp _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
-   destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as<- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAn|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as<- <-;exact W.
- injection E as<- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAn|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(YdAr st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;first[exact D|exact YdAn]].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[exact D|exact YdAn|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&Lw&Sh);exact(YdAp _ _ _ _ W Lw Sh).
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;exact YdAn].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact YdAn].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w&Lw&Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(YdAp _ _ _ _ W Lw Shw)_ _ E).
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(Dk&_).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAn|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(YdAr st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;first[exact D|exact YdAn]].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(YdAo(locals st)x val W);intros N;rewrite S;exact(YdAl _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(YdAq(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
-   destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as<- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- injection E as<- <-;exact W.
Qed.
 
Theorem YdAu {F} root(start:state 64 F)p s:code start=Yi ->decls_ok root=true ->word_locals start ->
reached root start p s ->word_locals s/\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws&Qp);pose proof(YP _ _ C _ _ Path)as Cs;split;[|exact(YdAs _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YdAo(locals s)x val Ws);intros N;rewrite<-H0;exact(YdAl _ _ D N).
- exact Ws.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(Q1&_);exact(YdAt(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs&_&L&_);exact(proj1(YdAr s _ vs body ls rt Cs L)).
- destruct H as(vs&_&L&_);exact(proj1(YdAr s _ vs body ls rt Cs L)).
- exact Ws.
- exact(YdAt(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w&Lw&Sh);exact(YdAp _ _ _ _ Ws Lw Sh).
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YdAo(locals s)key val Ws);intros N;rewrite H1;exact(YdAl _ _ D N).
Qed.
 
Lemma YdAv {F}(s:state 64 F)x v:word_locals s ->YdAj x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn[eval]in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End Qack.

Module Qacl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv Qnf Qack.
Open Scope N_scope.
Open Scope N_scope.
 
Definition word_value(e:exp 64):bool:=YdAe e||match e with Var Local x=>YdAj x|_=>false end.


Lemma YdAw {F}(u:state 64 F)e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(YdAf u e v S E)as(w& ->);reflexivity.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate L.
destruct(YdAv u x v W L E)as(w& ->);reflexivity.
Qed.


Section Sites.
Context {F:Type}.






End Sites.
End Qacl.

Module Qox.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv Qnf Qack QoO Qacl.
Open Scope N_scope.
 
Definition YdAx(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition YdAy:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(YdAx(snd d)))QoO.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with
| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x)then(y,N.max m n)::r else(y,m)::add_bound x n r end.
Definition YdAz:list(varname*N):=Eval vm_compute in
List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)QoO.all_decls[].
Definition YdB0(x:varname):option N:=
if existsb(fun n=>bool_decide(n=x))YdAy then None else
match List.find(fun p=>bool_decide(fst p=x))YdAz with Some(_,n)=>Some n|None=>None end.
Definition YnU(x:varname)(sh:shape):bool:=match YdB0 x with
|None=>true|Some b=>YdAx sh&& (size_of_shape sh<=?b)end.
Example guest_sizes_good:forallb(YcLt YnU)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn[LENGTH length];rewrite IH;lia]. Qed.
Lemma YdB1 {F}(s:state 64 F)x b v:YtJ YnU s ->YdB0 x=Some b ->
eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;pose proof(W x v E)as G;unfold YnU in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf&Le);apply N.leb_le in Le.
rewrite<-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if YdAe e then Some 1 else
match e with Var Local x=>YdB0 x|_=>None end.


Lemma YdB2 {F}(u:state 64 F)e n v:YtJ YnU u ->value_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(YdAe e)eqn:S.
- injection B as<-;destruct(YdAf u e v S E)as(w& ->);cbn;lia.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YdB1 u x n v W B E).
Qed.


Section Sites.
Context {F:Type}.


 




End Sites.
End Qox.

Module QqJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv Qnf Qack QoO Qacl Qox QbF.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma YdB3 {F} root(start:state 64 F)p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->
exists v,FLOOKUP(globals s)n=Some v/\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v&Gs&Sv);destruct Step;
try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma YdB4(vs:list(v 64))k d:(k<length vs)%nat ->
(length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn[List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn[nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma YdB5 {F}(s:state 64 F)x i b v:YtJ YnU s ->YdB0 x=Some b ->
eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as<-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(YdB1 s x b _ W B);cbn[eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn[flatten]in Whole;pose proof(YdB4 vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition YdB6(e:exp 64):option N:=match value_bound e with Some n=>Some n|None=>
match e with RField _(Var Local x)=>YdB0 x
|Var Global g=>if bool_decide(g=strlit "evm_empty")then Some 1 else None|_=>None end end.
Definition YdB7(dst value:exp 64):bool:=match Yjn dst,YdB6 value with
|Some k,Some n=>w2n k+8*n<=?280|_,_=>false end.
Definition YKy {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v/\shape_of v=One.
Lemma YdB8 {F}(u:state 64 F)e n v:YtJ YnU u ->YKy u ->YdB6 e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold YdB6;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as<-;exact(YdB2 u e _ v W Vb E).
- destruct e as[| []x| |i e| | | | | | | | | | | | ];try discriminate B.
+destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as<-.
destruct Em as(w&Gw&Sw);cbn[eval]in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YdB5 u x i n v W B E).
Qed.


Section Sites.
Context {F:Type}.


 




End Sites.
End QqJ.

Module Qyq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv Qnf Qack QoO Qacl Qox QbF QqJ Qao.
Open Scope N_scope.
 
Definition residual_stores {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YdB7 dst_e val_e=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YcLc rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YcLc rec ev a ->a<>byte_align dst).
 


 
Lemma YRp {F} root(start st:state 64 F)p f args pc ls sh:reached root start p st ->YN p f args ->
QJ.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End Qyq.

Module QDM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah QAm Qaa QZ QY Qap Quh QlI Qdv Qnf Qack QoO Qacl Qox QbF QqJ Qao Qyq.
Open Scope N_scope.
 
Definition YXj(p:prog 64):bool:=keeps_key(strlit "ev")neutral p&&keeps_key(strlit "cur_cont")neutral p.
End QDM.

Module Q8r.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import QV7.
Local Opaque evaluate Yi.
 
Theorem YdB9 {F}(s t:state 64 F)fp sp val:code s=Yi ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n q<=w2n sp/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y2m in First;[|exact C];destruct First as(Test&Next).
destruct(YOa _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yab fp n))by(unfold Yab;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y2m in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YOa _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(YavJ _ _ _ fp(Yab fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&_&G);exists(Yab fp n);split;[exact Cap|].
cbn[globals set_locals];exact G.
Qed.
End Q8r.

Module Qmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qcs Qkh QrR QaF4 QjD Qdk Qr4 ProtectedGlobal Qor Qda QU Qim Qay QbJ QkS QxT QlN Qax.
Import Qbu Qaa QaM QVF QiY Qiq Qdv Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YCT(p:prog 64):bool:=match p with
|Call _ f args|DecCall _ _ f args _=>Ybq1 f args||bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release")
|_=>false end.
Example neutral_sp_safe:forallb(YaG YCT neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdBA(p:prog 64):bool:=match p with
|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(YaG YdBA YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site YCT neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:Yqc root.
Lemma YdBB(s:state 64 F)p args:reached root en p s ->YN p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(YaT YCT neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YCT]in Good;
apply Bool.orb_false_iff in Good as(G&_);unfold Ybq1 in G;
rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;
apply Bool.negb_false_iff in G;
destruct args as[|x[|y tail]];try discriminate G;destruct x;try discriminate G;
match goal with k:varkind|-_=>destruct k end;try discriminate G;
unfold YbLV in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma YdBC(s:state 64 F)p args:reached root en p s ->YN p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(YaT YCT neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YCT]in Good;
apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma YdBD(s:state 64 F)p args:reached root en p s ->YN p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(YaT YCT neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YCT]in Good;
apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition YdBE:=forall st shape tail,
reached root en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->Yd7 cap(globals st).
Hypothesis Prior:YdBE.
Lemma YdBF p s q u:reached root en p s ->YbLL p s q u ->YXm(Yd7 cap)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YP _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLM in Ex;rewrite D in Ex;pose proof(Yb2K _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybq5 cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YazA in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YIe)by(right;exact K).
exact(Yaz8 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(YdBD s p args Site Here).
- apply(Ybq5 cap(globals s));try exact Ord;
intros k[<-|[<-|[]]];refine(YvW _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Ybq5 cap(globals s));try exact Ord;
intros k[<-|[<-|[]]];refine(YvW _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF Look)as(n&_&N& ->).
destruct(YyT n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(Yp4 n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yd1 _ _ _ _ _ _ _ _ Qay.release_lookup Look)as(w& -> &W& ->).
pose proof(YdBB s p args Site Here)as ->.
destruct(YbLm root en s p _ ls sh w Code RootLive Site Here Enter W)
as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCu _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YXk=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct Ord as(fp&sp&Fg&Sg&O).
destruct(YdB9(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q&Qle&G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(YdBC s p args Site Here).
Qed.

Lemma YdBG x:reached root en(fst x)(snd x) ->Yqc(fst x) ->YXm(Yd7 cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLB YIe(Yd7 cap)_ lower p s(YP _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Ybq5;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbLO p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YL9 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(YdBF _ _ _ _ Site Writer).
Qed.
Lemma YdBH p s q u:reached root en p s ->Yqc p ->child_run p s q u ->YXm(Yd7 cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbLO p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YdBG(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YdBF _ _ _ _ Site W).
Qed.
Lemma YdBI p s q u:reached root en p s ->Yqc p ->
Yd7 cap(globals s) ->child_run p s q u ->lower<=clock u ->Yd7 cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(YdBH _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdBH _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdBH _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdBH _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YdBJ(observe:prog 64->bool):
forallb(YaG observe YlV)(functions guestAst)=true ->Yd7 cap(globals en) ->forall p s,reached root en p s ->
observe p=true ->lower<=clock s ->Yd7 cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(Yqc p/\(lower<=clock s ->Yd7 cap(globals s))) \/excludes_site observe YlV p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Quiet].
+destruct(YbLO _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(YdBI _ _ _ _ Path Safe(Range ltac:(pose proof(YAD _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yeq observe YlV Closed _ _ _ _ _ _ C Enter(YbLQ f In)).
+right;exact(YC7 observe YlV Closed _ _ _ _ C H Quiet). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaT _ _ Closed p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
Theorem YdBK:Yd7 cap(globals en) ->forall p s,reached root en p s ->
YdBA p=true ->lower<=clock s ->Yd7 cap(globals s).
Proof. exact(YdBJ YdBA cap_observer_excluded). Qed.
End Cap.
Theorem YdBL {F} root(en s:state 64 F)cap p:code en=Yi ->
excludes_site YCT neutral root=true ->check_live false root=true ->Yqc root ->
Yd7 cap(globals en) ->reached root en p s ->YdBA p=true ->Yd7 cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YdBK root en C Ex Lv Sf cap(clock s)_ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(YaE _ _ _ _ Visit);lia.
Qed.
Theorem YdBM {F} root(en s:state 64 F)cap p(observe:prog 64->bool):
forallb(YaG observe YlV)(functions guestAst)=true ->code en=Yi ->
excludes_site YCT neutral root=true ->check_live false root=true ->Yqc root ->
Yd7 cap(globals en) ->reached root en p s ->observe p=true ->Yd7 cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(YdBJ root en C Ex Lv Sf cap(clock s)_ observe Closed Init p s Path Mark(N.le_refl _)).
intros st sh tail Visit Earlier.
exact(YdBL root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
 
Theorem YYC {F} root(en t:state 64 F)cap r:code en=Yi ->
excludes_site YCT neutral root=true ->check_live false root=true ->Yqc root ->
Yd7 cap(globals en) ->evaluate(root,en)=(r,t) ->Y7e r ->Yd7 cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(YdBG root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(YdBL root en st cap _ C Ex Lv Sf Init Visit
ltac:(cbn[YdBA];apply bool_decide_spec;reflexivity)).
Qed.
End Qmr.

Module QAD.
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
Import SourceSemantics Parameters.
Import QT QN QU QQ QZ QY QAH Qap QcZ QbF Quh QbX QlI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
|marked_base ev:w2n base+104<=w2n ev ->YH ev ->Yj s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev
|marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->YH ev ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->
kind<>n2w 0 ->Yj s rec 48=panSem.Word m48 ->Yj s rec 56=panSem.Word m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->
w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition Yv8 {F}(s:state 64 F)base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
marked_chain s base rec ev/\Yj s base 0=panSem.Word oev/\Yj s base 8=panSem.Word ocont.
Definition YJ4(rec ev a:word 64):=YcLc rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma YdBN {F}(s:state 64 F)base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma YdBO {F}(s:state 64 F)base oev ocont rec ev:Yv8 s base oev ocont rec ev ->YcLb s base oev ocont rec ev.
Proof. intros(Ev&Cc&Ch&O0&O8);exact(conj Ev(conj Cc(conj(YdBN s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma YdBP {F}(s t:state 64 F)base rec ev:marked_chain s base rec ev ->
(forall a,YJ4 rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold Yj in*;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->Yj t rec k=Yj s rec k).
{ intros k Kk;unfold Yj;apply Keep;unfold YJ4,YcLc;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(YcLd s base prev parent(YdBN s base prev parent Tail))as(Bp&_);lia.
Qed.
Lemma YdBQ {F}(s t:state 64 F)base oev ocont rec ev:Yv8 s base oev ocont rec ev ->
(forall a,YJ4 rec ev a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->Yv8 t base oev ocont rec ev.
Proof.
intros(Ev&Cc&Chain&O0&O8)Keep Et Ct.
pose proof(YdBN s base rec ev Chain)as Fc.
destruct(YcLd s base rec ev Fc)as(B&R).
assert(Base:forall k,k<=16 ->Yj t base k=Yj s base k).
{ intros k Kk;unfold Yj;apply Keep;left;destruct(YcLe s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(YcLg s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(YdBP s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma YJq {F}(s t:state 64 F)base oev ocont rec ev:memory t=memory s ->globals t=globals s ->
Yv8 s base oev ocont rec ev ->Yv8 t base oev ocont rec ev.
Proof.
intros M G P;apply(YdBQ s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
 
Lemma YdBR(rec ev a:word 64):w2n rec+104<=w2n ev ->YJ4 rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End QAD.

Module QEB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah Qax QAm Qaa QZ QY Qap Quh QlI Qdv Qnf QoO Qox QqJ Qyq QDM QAD QU QAH.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition mark_store(p:prog 64):bool:=match p with
|panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) ||bool_decide(k=n2w 56))
|_=>false end.
Example neutral_no_mark_store:forallb(YaG mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y5Z {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YdB7 dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YJ4 rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YJ4 rec ev a ->a<>byte_align dst).
Lemma YdBS {F}(u:state 64 F)dst_e val_e(rec ev dst:word 64)v(a:word 64):
YtJ YnU u ->YKy u ->YdB7 dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold YdB7;destruct(Yjn dst_e)as[k|]eqn:O;[|discriminate];destruct(YdB6 val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(YdAg u dst_e k ev dst O Ev D).
pose proof(YdB8 u val_e n v W Em Nb V)as Len.
apply(YcLs ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem YdBT {F} root(start s t:state 64 F)p r base oev ocont rec ev:
code start=Yi ->Ypk root=true ->reached root start p s ->
YXj p=true ->decls_good YnU p=true ->excludes_site mark_store neutral p=true ->
YtJ YnU s ->YKy s ->
Yv8 s base oev ocont rec ev ->Y5Z root start ->
evaluate(p,s)=(r,t) ->Yv8 t base oev ocont rec ev/\(forall a,YJ4 rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&Kcc).
pose proof(YP _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&Cc&Chain&_);destruct(YcLd s base rec ev(YdBN s base rec ev Chain))as(B&R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(Yak(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|
rewrite(proj2(Yak(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,YJ4 rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(YcLU p s a 0 Cs _(p,s)(reached_root _ _)(Y1G _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu&Cu).
destruct(YdB7 e value)eqn:G.
*destruct Em as(w&Gw&Sw).
assert(Es:YKy u).
{ destruct(YdB3 p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdBS u e value rec ev dst v a(proj1(YcM2 YnU guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(YdBR rec ev a B Cell)).
*pose proof(YaT mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(Yn _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu&Cu).
exact(Resb e value u dst rec ev(Yn _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(YdBQ s t base oev ocont rec ev Placed Keep).
- exact(Yap(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(Yap(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
 
Theorem YdBU {F}(u u1 u2:state 64 F)base oev ocont rec ev parent k:
Yv8 u base oev ocont rec ev ->Ya u(strlit "rec")rec ->Ya u(strlit "parent")parent ->
Yj u rec 0=panSem.Word parent ->Yj u rec 16=panSem.Word k ->k<>n2w 0 ->
evaluate(Y2Q,u)=(None,u1) ->evaluate(YVZ,u1)=(None,u2) ->
exists prev m48 m56,Yv8 u2 base oev ocont prev parent/\w2n ev+280<=w2n prev/\
Yj u rec 48=panSem.Word m48/\Yj u rec 56=panSem.Word m56/\w2n m56<=w2n m48/\w2n m48<=w2n prev/\scratchStart<=w2n m56/\
memory u2=memory u.
Proof.
intros(Ev&Cc&Chain&O0&O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as<-;contradiction. }
rewrite Saved in P0;injection P0 as<-.
destruct(YcLX _ _ _ _ E1)as(v1&V1& ->);cbn[eval]in V1;unfold Ya in P;rewrite P in V1;injection V1 as<-.
destruct(YcLX _ _ _ _ E2)as(v2&V2& ->).
assert(Ru:Ya(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(YXB _ _ _ _(Ybd _ _ _(n2w 8)Ru)V2)as(w& -> &Mw).
change(Yj u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as<-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(YdBP u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));
cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QEB.

Module Qacm.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qgp Qnu.

Import Qgu Qag QbF QQ QJ Qa5x.
Lemma YdBV {F} fn args p(s t:state 64 F)out:
evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qacm.

Module Qmi.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qgp Qnu.

Import Qgu Qag QbF Qa5x QQ QJ Qacm.
Definition YIK(rec:word 64)(a:word 64):=exists off,off<104/\a=(rec+n2w off)%w.
 
Definition YdBW {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma YdBX {F} root(start:state 64 F)ok:YdBW(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBW R fs_ok)fields(s t:state 64 F)rec ret:
R(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,
R(Yh guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\
Yaww fields s entry rec/\(forall a,~YIK rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &L&Call&End).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(YdBV _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _<- _;apply bool_decide_spec;reflexivity));exists[];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YcO _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(YbH s u _(Var Local key)_ w(Ydx _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
destruct(IH u(Cl _ _ _ _ Path(seq_right_run _ _ _ _ Put)ltac:(intros;discriminate)ltac:(intros;discriminate)) (YQ _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))
as(entry&last&out&At&Code&Cur&Fields&Upper&Start&End).
+intros i k H;destruct(Keys i k(or_intror H))as(Rb&x&X);split;[exact Rb|exists x;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
*intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
*destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Ydn rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem YdBY {F} root(start:state 64 F)fields(s t:state 64 F)rec ret:
reached root start(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,
reached root start(Yh guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\
Yaww fields s entry rec/\(forall a,~YIK rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof. exact(fill_resume_record_frame_R(reached root start)(YdBX root start fs_ok)fields s t rec ret). Qed.
Theorem YdBZ {F} root(start s t:state 64 F)rec ret:
reached root start YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall off,Ya s(strlit "out_start")off ->Yj entry rec 72=panSem.Word off) /\
(forall size,Ya s(strlit "out_size")size ->Yj entry rec 80=panSem.Word size) /\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmC in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YIJ,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YIJ ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YIJ List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfD List.map List.In];intuition))as(x&X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YIJ)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity. }
destruct(YdBY root start YIJ u last rec ret Here Map Rec Ks Tail)
as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qmi.

Module QDN.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qgp Qnu.

Import Qgu Qag QbF Qa5x QQ QJ Qacm Qmi.
 
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBW R fs_ok)(s t:state 64 F)rec ret:
R YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmC in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YIJ,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YIJ ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YIJ List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfD List.map List.In];intuition))as(x&X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YIJ)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YIJ u last rec ret Here Map Rec Ks Tail)
as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem YdBa {F} root(start s t:state 64 F)rec ret:
reached root start YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof. exact(resume_record_marks_R(reached root start)(YdBX root start fs_ok)s t rec ret). Qed.
End QDN.

Module QER.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag QJ Qaf QbX QAm Qwg Qyl Qaa Qbu Qap Quh QlI Qdv QoO Qox QqJ Qyq QDM Qmr Qda Qnc QbF Qkh QrR Qcs Qr4 QkS Qax.
Import alignment.
Import Parameters.
 
Definition open_ready {F}(u:state 64 F)msg:=exists fp sp len gas bank,
FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp/\(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64/\
Yj u msg 120=panSem.Word len/\w2n len+63<dimword 64/\Yj u msg 40=panSem.Word gas/\Yj u msg 48=panSem.Word bank.
Example start_child_fragments:
YXj Yge=true/\decls_good YnU Yge=true/\excludes_site YCT neutral Yge=true/\
check_live false Yge=true/\
YXj YmC=true/\decls_good YnU YmC=true/\excludes_site YCT neutral YmC=true/\
check_live false YmC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdBb:Yqc Yge.
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdBc:Yqc YmC.
Proof. intros k In;cbn[YIe List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.


Definition YdBd(f:funname):bool:=neutral f&&negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qah.entry_ok(strlit "evm_empty")YdBd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")YdBd Yge=true.
Proof. vm_compute;reflexivity. Qed.
End QER.

Module QM6.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt QJ Qay QjB Qce Qah Qpe Qph Qa3 Qag Qgu QQ.
Definition YdBe:=(match Yh guestFn_start_child with Dec _ _ _(Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip)end).


Definition start_setup(p:prog 64):=no_body_return p&&keeps_key(strlit "ev")YmA p&&keeps_key(strlit "cur_cont")YmA p&&Ygk(strlit "cm")p&&Ygk(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=YdBe in start_setup a=true/\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YWH {F} (s:state 64 F)parent prev msg kind:=
code s=Yi/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\Ya s(strlit "cm")msg/\Ya s(strlit "kind")kind.
Lemma YdBf {F} p q(s t:state 64 F)ret parent prev msg kind:start_setup p=true ->
YWH s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\YWH u parent prev msg kind/\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros((((Flow&E) &R) &M) &K) (Cs&Ev&Rec&Msg&Kind)Run.
destruct(Ydq p q s t ret(YbM8 _ Flow)Run)as(u&Pre&Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold YWH,Ya;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(Yap _ _(proj1 active_writer_table)(p,s)Cs E _ _ Pre),(Yap _ _(proj2 active_writer_table)(p,s)Cs R _ _ Pre),
(Ylt _ _ M _ _ _ Pre I),(Ylt _ _ K _ _ _ Pre I);auto.
Qed.
End QM6.

Module QIm.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import QVz Qr4 QIt Qf5 QM6.
Definition YdBg {F} f:=forall vs p ls rt,lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@YbNN F p.
Local Opaque Yi.
Lemma YdBh {F} allow f d: @YbNO F allow ->
FLOOKUP Yi f=Some(YbNL d,(Yh d,One)) ->check_quiet allow(Yh d)=true ->@YdBg F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(YbNP _ Env _ Check).
Qed.
Local Transparent Yi.
Definition quiet_names names(f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma YdBi {F} names:(forall f,List.In f names ->@YdBg F f) ->@YbNO F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k&In&Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition YdBj:=map strlit["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma YdBk {F}:@YbNO F(quiet_names YdBj).
Proof.
apply YdBi;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(YdBh(fun _=>false)_ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdBh(fun _=>false)_ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdBh(fun _=>false)_ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma YdBl {F}:@YdBg F(strlit "frame_exception").
Proof. apply(YdBh _ _ guestFn_frame_exception YdBk);vm_compute;reflexivity. Qed.
Lemma YdBm {F}:@YdBg F(strlit "frame_start").
Proof.
apply(YdBh(quiet_names[strlit "frame_exception"])_ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply YdBi;intros f[<-|[]];exact YdBl.
Qed.
Lemma YdBn {F}:@YbNN F YmC.
Proof.
apply(YbNP(quiet_names[strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply YdBi;intros f[<-|[<-|[]]];[exact YdBm|].
intros vs p ls rt L;exact(YdBk(strlit "state_snapshot")_ _ _ _ eq_refl L).
Qed.
End QIm.

Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbX Qaf Qbu Qah Qax QAm Qaa QZ QY Qap Quh QlI Qdv Qnf QoO Qox QqJ Qyq QDM QAD QEB QU QAH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition YdBo {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->YdB7 dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem YdBp {F} root(start s t:state 64 F)p r base oev ocont rec ev:
code start=Yi ->Ypk root=true ->reached root start p s ->
YXj p=true ->decls_good YnU p=true ->excludes_site mark_store neutral p=true ->
YtJ YnU s ->YKy s ->Yv8 s base oev ocont rec ev ->YdBo root start ->
evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run a La.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&_).
pose proof(YP _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&_&Chain&_);destruct(YcLd s base rec ev(YdBN s base rec ev Chain))as(B&R).
destruct(Ytu ev R)as(_&Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in*;lia).
refine(YcLU p s a 0 Cs _(p,s)(reached_root _ _)(Y1G _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))
by(rewrite(proj2(Yak(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(YdB7 e value)eqn:G.
+destruct Em as(w&Gw&Sw).
assert(Es:YKy u).
{ destruct(YdB3 p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdBS u e value rec ev dst v a(proj1(YcM2 YnU guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(or_introl Below)).
+pose proof(YaT mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(Yn _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(Yn _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.

Module Qacn.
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
Import alignment.
Import QbX Qbu Qo0 QJ Qbl QaCv Qa12 QaP QAO QdR.
Theorem YdBq {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YLg addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YZ0;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXO s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y54.
+apply YZ0;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YcNl YbeB].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YEE _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybj _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.

Lemma YdBr {F} dst size addr full d p:
zero_block d p ->Ya0Y(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@YcNn F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x&Bound&Cur&D)E.
pose proof(Ya0Z(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YAE x size d);split;[apply Ya0X,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(Ya7R _ _ _(YcNo d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YYF s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YdBq d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3b p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[YuV]in NI;rewrite word_add_n2w in NI.
pose proof(YoX _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[YuV]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YoX _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[YuV]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.

Theorem YdBs {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YeW(Yh guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply YbeC;intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y3X(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y3X in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y4O en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y4O st dst size ->YLg addr cmd st)by exact(Safe en C q t More)end.
apply(YcNs dst size addr).
2:{ apply YcNs;[|apply YcNs;[|intros st _;apply YZ0;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdBr dst size addr true 8)|apply(YdBr dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3E guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YcNr,YcNq.
all:first[apply(YdBr dst size addr true 32)|apply(YdBr dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3E guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qacn.

Module QqS.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag QJ Qaf QbX QAm Qwg Qyl Qaa Qbu Qap Quh QlI Qdv QoO Qox QqJ Qyq QDM Qmr Qda Qnc QbF Qkh QrR Qcs Qr4 QkS Qax QAD QEB QDN QER Qgp Qe8 QIm QIt Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacn QaCv Qax.
Import list.
Import alist.
Open Scope N_scope.
 
Section Family.
Context {F:Type}(W:funname->bool).
 
Definition YdBt(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h|_=>True end.
Definition YdBu(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,
W f=true/\YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s) /\YdBt p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start
|av_child p s q u:reached_av root start p s ->child_run p s q u ->~YdBu p s q u ->reached_av root start q u.
Definition YdBv root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,
reached_av root start p s/\W f=true/\YN p f args/\entry_call s f args q ls rt/\e=set_locals ls(dec_clock s).
Lemma Y4y root(start:state 64 F)p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
 
Lemma YdBw root(start:state 64 F)p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~YN p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f&a&_&_&_&H&_);exact(N f a H). Qed.
Lemma YdBx root(start:state 64 F)p s q u f a:reached_av root start p s ->child_run p s q u ->YN p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&Wg&H&_).
destruct p;cbn[YN]in Here,H;try contradiction;destruct Here as[->_];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma YdBy root(start:state 64 F)k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Theorem YdBz root(start:state 64 F)q u:reached root start q u ->
reached_av root start q u \/exists body e,YdBv root start body e/\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body&e&Call&In)].
+destruct(classic(YdBu p s q u))as[(f&args&ls&rt&Wf&Here&Entry& -> &_)|Not].
*right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
*left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
 
Definition YdC0(low:word 64->Prop)root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->YdB7 dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem YdC1 low root(start:state 64 F):YdC0 low root start ->
(forall body e,YdBv root start body e ->forall a,low a ->YeW body e a) ->
YdBo low root start.
Proof.
intros(Av&Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(YdBz _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(YdBz _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
 
Definition YdC2 root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->YdB7 dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YJ4 rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YJ4 rec ev a ->a<>byte_align dst).
Theorem YdC3 root(start:state 64 F):code start=Yi ->(forall f,W f=true ->neutral f=true) ->
YdC2 root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->YN p f args ->entry_call s f args q ls rt ->
forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->YJ4 rec ev a ->YeW q(set_locals ls(dec_clock s))a) ->
Y5Z root start.
Proof.
intros C0 Nw(Av&Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(YdBz _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(YP _ _ C0 _ _(Y4y _ _ _ _ Ap))as Cs.
destruct(YcLr s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(YdBz _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(YP _ _ C0 _ _(Y4y _ _ _ _ Ap))as Cs.
destruct(YcLr s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.

 
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma YdC4 root(start:state 64 F)p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.


 




Lemma YdC5 root(start:state 64 F)p s:YdC2 W root start ->reached_av W root start p s ->YdC2 W p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(YdC4 _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(YdC4 _ _ _ _ _ _ Rp R)).
Qed.
Lemma YdC6 low root(start:state 64 F)p s:YdC0 W low root start ->reached_av W root start p s ->YdC0 W low p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(YdC4 _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(YdC4 _ _ _ _ _ _ Rp R)).
Qed.


End Transfer.
End QqS.

Module QmC.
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
Import Qag QcD Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qacj Qam Qbm QeF Qe2 QdP Qds QfU Qbg QqS.
 
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader Yi guestAst evaluate.
Section YdC7.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcE root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u.
Lemma YZn(x y:state 64 F):Yy y=Yy x ->Lift x ->Lift y.
Proof. intros E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma YdC8(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma YdC9:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma YdCA n site f args:YEy(effect_function boundary n)f=true ->YN site f args ->
YcE root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(YZn x t);[exact(YbQ 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply YdC8;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(YoW root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma YdCB n p:Yef(effect_function boundary n)p=true ->YdW root start Lift p.
Proof using Type*.
intro Check;refine(Yyl root start Lift YZn _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(YZn x t);[exact(Ydk _(YbQ 5)q Pass x t r(YP _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(YdCA n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=Yef(effect_function boundary n)q=true \/RO q=true.
Lemma YdCC kind f args(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False|_=>True end) ->YdBu(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma YdCD key sh f args q(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->
YdBu(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma YdCE p(s:state 64 F)q u:RO p=true ->child_run p s q u ->~YdBu(eff_B boundary)p s q u ->code s=Yi ->
Lift s ->RO q=true/\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in*;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(YZn _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(YZn s u);[exact(Ydk _(YbQ 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[]k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro|_=>idtac end);
(apply(YdCC _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(YZn _ _ eq_refl L)]|].
exfalso;apply NE;apply(YdCD key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(YZn _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(YZn s u);[|exact L].
exact(Ydk _(YbQ 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[]k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs&A&Look&_);rewrite C in Look.
apply(YZn s _);[|exact L].
exact(YbQ 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YdCF n p(s:state 64 F)q u:Yef(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~YdBu(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold Yef in Ck;unfold RO in Ro;destruct Edge;cbn[YeR]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(YZn _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(YdCB n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck|_=>idtac end);apply andb_true_iff in Ck as(_&Wo).
unfold YEy in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCC(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCC(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZn _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(YZn _ _ eq_refl L)]|].
destruct Ck as(Wo&_);unfold YEy in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCD key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCD key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZn _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(YZn _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfQ p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(YdCB n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(YZn _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(YZn u _ eq_refl(YdCA n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem YdC7 q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x/\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(YdC9 Ps)|exact Ck0].
- destruct IH as(L&n&Ck).
pose proof(Y4y _ _ _ _ _ R)as At;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+destruct(YdCE p s q u Ro Edge NE C L)as(Rq&Lu);split;[exact Lu|exists n;right;exact Rq].
+destruct Ck as[Ck|Ck];[|congruence].
destruct(YdCF n p s q u Ck Ro Edge NE At L)as(Cq&Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y4y _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YdC8;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(YdC7 q x Ck0 Ps R))].
Qed.
End YdC7.
End QmC.

Module PlacedSites.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS.
Local Opaque Yi guestAst evaluate dispatcher arithmetic_reader.
 
Definition placed_at {F}(ev:word 64)(x:state 64 F):=YF x ev/\Ygq x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.






End PlacedSites.
End PlacedSites.

Module QoQ.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qd4.
Lemma YTp {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:
mapped s ->Ybh s ->YF s parent ->Yqb s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->
w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y8 t ->
exists child rec,ret=ValWord child/\YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ygq t child/\Yj t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run(hp&fp&top& (Hp&Fp&Top) &_&_&Floor&Order&_).
destruct(YbV2 s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)
as(child&rec&base& -> &Ev&Cur&Arena&Below&Bank&_&Ptr&Height&Cap).
destruct Arena as(f' &sp' &Fp' &Sp' &Left&Right).
rewrite Fp in Fp';injection Fp' as<-;rewrite Top in Sp';injection Sp' as<-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32/\0<32<=1024/\scratchStart<=w2n base/\w2n base+32*32<=w2n child/\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End QoQ.

Module QBo.
Import QSH QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL Qacd Qiy Qace QVa Qb7 QjP Q8d Qeh QYo QaH Qbn Qf4 Qap QnO Qd3 QbZ QbF Qdh Qbp Qah QaF Qd4 Qa6.
Lemma YVY {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->Ygq s ev ->Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Ybh t/\Ygq t ev.
Proof.
intros M Empty Ev Fr Cur Gap(base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Hi&Lo&Low&Ordered&Top)Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(Yap k helpers _(Ymy,s)(proj1 M)_ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->Yd0b t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(Yd0d s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Ydn in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8(or_introl eq_refl))as(Et&Ct&Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w&Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold Yj;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QBo.

Module Qcg.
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

Import Qd4 Qgy QBo QaF.
Definition Ya3 {F}(s:state 64 F)ev rec:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygq s ev.
Lemma YhZ {F}(s t:state 64 F)ev rec:Yy t=Yy s ->Ya3 s ev rec ->Ya3 t ev rec.
Proof.
intros E(V&C&B&P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|exact(YdAQ s t ev E P)]]].
Qed.
Theorem YdCG {F}(s t:state 64 F)ev rec ret:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->YjL s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ya3 t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&_).
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Ya3 before ev rec).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- exact(YhZ s before ev rec(eq_trans Eq(YdA9 s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))Live).
- destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(YdA9 s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
destruct(YhZ s st ev rec(eq_trans(f_equal(@Yy F)Hst)Same)Live)as(V&R&B&P).
exact(YhZ u before ev rec(f_equal(@Yy F)Res) (YVY st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(YhZ last t ev rec End);destruct Pre as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YJD _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qcg.

Module Qb9.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QTE Qab8 Qab9 Qab3 Qaq QabN QabP.
Definition YNP {F}(s:state 64 F)tab off:word 64:=theWord(Yj s tab off).
Definition YBH {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(YNP s tab 0))(w2n(YNP s tab 8)/8)
(Build_table_arrays(YNP s tab 32)(YNP s tab 40)(YNP s tab 48)(w2n(YNP s tab 80)/2)).
Lemma YqK {F}(s:state 64 F)hp r:
Ybe s hp r ->YBH s(Yx r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&pos&next&live&slots&Lay&Head&_).
change(YdE s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
change(Ydf s tab(YrG slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YBH,YNP;cbn[Yx];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yz)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Ya7 {F}(s:state 64 F)hp stop a b:
Ybe s hp a ->Ybe s stop b ->Yx a=Yx b ->a=b.
Proof. intros A B Same;rewrite<-(YqK s hp a A),<-(YqK s stop b B);now rewrite Same. Qed.
End Qb9.

Module Qaco.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm.
Definition YdCH {F}(s:state 64 F)hp msg(other:list table_instance):=
exists account storage,List.Forall2(YaR s msg)message_access_rows[account;storage] /\
YCB s account/\YCB s storage/\
exists owns,YcY s hp owns(other++[account;storage]) /\
List.NoDup(map Yx(other++[account;storage])).
Lemma YdCI {F}(s:state 64 F)hp msg child other:
YdCH s hp msg other ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->
Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
exists account storage,Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yav(YZ storage)account.
Proof.
intros(a&b&Rows&A&B&owns& (Items&Apart) &Unique)Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da&Sa) &Wa&_),RB as((Db&Sb) &Wb&_).
change(Yj s msg 152=Word(Yx a))in Sa.
change(Yj s msg 160=Word(Yx b))in Sb.
assert(Ia:List.In a(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:Yx a<>Yx b).
{ rewrite map_app in Unique;change(List.NoDup(map Yx other++[Yx a;Yx b]))in Unique.
apply(List.NoDup_remove_2(map Yx other)[Yx b](Yx a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold Yaa,Yj in*;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End Qaco.

Module QhE.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq.
Definition YdCJ(child:word 64)(b:word 64)(n:N):=b=child/\n=280.
Definition YeT {F}(s:state 64 F)hp child account storage:=
Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yav(YZ storage)account/\Yav(YdCJ child)account/\Yav(YdCJ child)storage.
Lemma Y7G {F}(s:state 64 F)floor r child:
Ybe s floor r ->w2n floor<=w2n child ->Yav(YdCJ child)r.
Proof.
intros(Base&Width&Wide&Contents)Low b len c n[-> ->]Seg;right.
destruct(YcA s floor _ _ _ _ Contents Base Wide c n Seg)as(_&_&End);lia.
Qed.


Lemma YdCK {F}(start:state 64 F):
(forall s child,reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->
Ya s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64/\YeT s hp child a b) ->
Yd7T start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp&a&b&Room&Pa&Pb&Wa&Wb&Ra&Rb&Sep&ChildA&ChildB).
exists hp,a,b;exact(conj(proj1(Yd7D a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End QhE.

Module Qoh.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Q3h Qbj QUT QabZ Qabd Qaba.
Theorem Ykj {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcZ a in
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YnB base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd6v s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcZ;lia).
assert(Rdy:YvD s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yble s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Len Top Apart Run cell Own).
+refine(Yd75 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qoh.

Module Qacp.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK Qbj QUT QB1 Qabh QZe Qbz.

Import Qoh QzR QhE QeP QjI.
Theorem YdCL {F}(s t:state 64 F)hp child account storage target key value ret:
YeT s hp child account storage ->YH child ->
Ybe s hp target ->Yav(YZ account)target ->Yav(YZ storage)target ->
Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx target) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YeT t hp child account storage.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(Ykj s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(YK2 s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,YaP s hp r ->Yav(YZ r)target ->YaP t hp r).
{ intros r R Sep;apply(Yep s t hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Contents) &_).
intros b n x Seg Own;destruct(YcA s hp _ _ _ _ Contents Base Wide b n Seg)as(Low&Len&Top).
exact(W b n x Low Len Top(proj1(Yfg _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply High;destruct Fr as(Low&End&_);change(w2n Yz<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeT;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qacp.

Module QwC.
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
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz.
Lemma YEl {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\YeT s hp child a b.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya7 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya7 s floor hp b storage(proj1 Rb)Bready Pb)).
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold YeT;rewrite Ac,St;unfold Yaa;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite<-Aeq in Aready;rewrite<-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End QwC.

Module Qnr.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygq s ev/\YcV s bs pl rows n bo arr tx log builder msg fence first.
End Qnr.

Module QIC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Theorem YdCM {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,reached driver s YV x ->evaluate(YV,x)=(None,y) ->
source_work YI YV x=Some j ->lower<=clock y ->Live x ->
Result y/\(Yao Yar y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaN YI driver s)as(k&W).
destruct(YahX s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->reached driver s Yca u ->Result u ->(Yao Yar u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros At Before More;[exact Before|].
destruct(YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YA5 _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(YaxJ s));[exact(Rf s(Yc4 s)eq_refl R0)|intros _;exact(Lf s(Yc4 s)eq_refl L0)].
Qed.
End QIC.

Module QJa.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qii QBN QII Qdy Qae Qk4 QlJ QJe QqB Qqi QaFW QBz QaFb QaFi QaFh QaAj Qbg.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Lemma YdCN {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->
evaluate(YPn,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOn).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMe _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdT entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdCO {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y2Z,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQu,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y2Z with Seq ?p ?q=>destruct(Ydq p q s t ret(fun a b w R=>Ymh p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVI s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbQ 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydq p q entry z ret(fun a b w R=>Ymh p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVK entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdCP {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->
evaluate(YPn,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(YbtX _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOn).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMe _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(YbtX _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdT entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.

Lemma YdCQ {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y2Z,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQu,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y2Z with Seq ?p ?q=>destruct(YbtY(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVI s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbtX _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbQ 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YbtY(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVK entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QJa.

Module QKy.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.




Example immediate_tail_checked:Yef(effect_function YcH 2)YQu=true.
Proof. vm_compute;reflexivity. Qed.
End QKy.

Module Qacq.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Definition YdCR key:exp 64:=Op Add[Var Local(strlit "stk");Panop Mul[Op Sub[Op Sub[Var Local(strlit "sp");panLang.Const(n2w 1)];Var Local key];panLang.Const(n2w 32)]].
Definition YdCS(base sp index:word 64):=(base+n2w(32*(w2n sp-1-w2n index)))%w.
Lemma YdCT {F}(s:state 64 F)key base sp index:
Ya s(strlit "stk")base ->Ya s(strlit "sp")sp ->Ya s key index ->w2n index<w2n sp ->
eval s(YdCR key)=Some(ValWord(YdCS base sp index)).
Proof.
intros B H I Range;cbn[YdCR eval extra.OPT_MMAP];rewrite B,H,I;cbn.
assert(U:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
assert(V:w2n(sp-n2w 1-index)%w=w2n sp-1-w2n index)by(rewrite word_sub_w2n;[now rewrite U|rewrite word_ls_w2n;apply N.leb_le;lia]).
rewrite(proj1 WORD_ADD_0).
change(Some(ValWord(base+(sp-n2w 1-index)*n2w 32)%w)=Some(ValWord(YdCS base sp index))).
unfold YdCS;
replace(32*(w2n sp-1-w2n index))with(w2n(sp-n2w 1-index)%w*32)by lia.
rewrite<-word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Lemma YdCU(base sp index cap ev:word 64):
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n index<w2n sp ->
w2n base<=w2n(YdCS base sp index) /\w2n(YdCS base sp index)+32<=w2n ev.
Proof.
intros Fit Size I;unfold YdCS;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qacq.

Module QGQ.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVA n)].
Lemma push_charge_checked n:Yef(effect_function YcH 1)(push_charge n)=true.
Proof. reflexivity. Qed.
End QGQ.

Module Qacr.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Yba(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
End Qacr.

Module QQ8.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qii QBN QII Qdy Qae Qk4 QlJ QJe QqB Qqi QaFW QBz QaFb QaFc QXS.
Definition YdCV(b:N):exp 64:=
Op Sub[Var Local(strlit "op");Const(n2w 143)].
Definition YdCW b:prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "op_swap")[YdCV b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match Ygc(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YdCX:=List.map N.of_nat(List.seq 144 16).
Example reflected_swap_routes:
List.map routed_leaf YdCX=List.map(fun b=>Some(YdCW b))YdCX.
Proof. vm_compute;reflexivity. Qed.
Lemma YdCY b:144<=b<=159 ->routed_leaf b=Some(YdCW b).
Proof.
intros Range;apply(YbtG _ _ _ _ reflected_swap_routes).
unfold YdCX;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YdCZ {F} (s:state 64 F)b:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->eval s(YdCV b)=Some(ValWord(n2w(b-143))).
Proof.
intros Range O;unfold YdCV;cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 143)%w)=Some(ValWord(n2w(b-143)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 143:word 64)%w)YdCX=List.map(fun i:N=>w2n(n2w(i-143):word 64))YdCX)by(vm_compute;reflexivity).
assert(In:List.In b YdCX)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YbtG _ _ _ _ Table In).
Qed.
Definition YdCa(n:word 64):=FEMPTY|+ (strlit "item",ValWord n).
Lemma YdCb n:
lookup_code Yi(strlit "op_swap")[ValWord n]=Some(Yh guestFn_op_swap,(YdCa n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_swap")=Some([(strlit "item",One)],(Yh guestFn_op_swap,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YdCc {F} b(s t:state 64 F)rv:
144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(YdCW b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(Yh guestFn_op_swap,set_locals(YdCa(n2w(b-143)))(dec_clock s))=(Some(panSem.Return v),u) /\Yy t=Yy u.
Proof.
intros Range C O Run;unfold YdCW in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdCZ s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdCb in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Lemma YdCd {F} b(s t:state 64 F)rv:
144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(YdCW b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(Yh guestFn_op_swap,set_locals(YdCa(n2w(b-143)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yy t=Yy u.
Proof.
intros Range C O Run;unfold YdCW in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdCZ s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdCb in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
End QQ8.

Module Qzm.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr.
Definition YdCe(b:N):= ((95<=?b) && (b<=?127)) ||Yws YcH 3(n2w b).
End Qzm.

Module Qacs.
Import QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL QjP Qacd Qiy QgH Qb7 QVa Qap QaF Qch.
Lemma YdCf {F}(post u:state 64 F)rec:
code post=Yi ->globals u=globals post ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=dimword 64 ->
caller_path(Ykz "frame_start")Ycg u prepared post ->
forall a,w2n a<scratchStart ->memory u a=memory post a.
Proof.
intros C G Cur Low Fit Path a Small;rewrite G in Cur.
destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
rewrite<-Mt;apply Keep;intro E;subst a;rewrite Yq in Small by lia;lia.
Qed.
End Qacs.

Module Qb8.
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
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE Qap Qbz.
Definition Ybg {F}(s:state 64 F)child msg:=
Yaa(memory s)child 168=Yaa(memory s)msg 152/\Yaa(memory s)child 176=Yaa(memory s)msg 160.
Lemma Ynu {F}(s t:state 64 F)child msg:
memory t=memory s ->Ybg s child msg ->Ybg t child msg.
Proof. unfold Ybg;now intros ->. Qed.
Lemma YdCg {F}(s t:state 64 F)bs tx msg fence first owns child:
YaU s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child ->
(forall addr,YHb owns addr ->memory t addr=memory s addr) ->
Ybg s child msg ->Ybg t child msg.
Proof.
intros G Region Fr Keep(Ac&St).
pose proof G as(hp&old&fresh&warm&_&_&_&_&_&_&MsgEnd&First&_).
destruct Fr as(Scratch&End&_);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Keep;right;change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Keep;assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)). }
unfold Ybg;rewrite !C,!M by lia;auto.
Qed.
End Qb8.

Module QaR.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA Qfi QaI QcW.
Definition Y7 {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
YcY s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma YBM {F}(s:state 64 F)bs tx msg fence first owns:
YaU s bs tx msg fence first owns ->
Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Group&Unique&Bounds).
exists h,os,fs,ws;exact(conj H(conj A(conj Max(conj Bs(conj Tx(conj Fence(conj Msg(conj Top(conj B(conj T(conj O(conj R(conj W(conj(Y3Y s h owns _ Group)(conj Unique Bounds))))))))))))))).
Qed.
Lemma Yp3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet stop:
let base:=YS bs pl rows n bo arr tx log builder fence first in
Y7 s bs tx msg fence first(Yah base packet stop) ->
Yam s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros base(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W& (Members&Apart) &Unique&Bounds).
exists h,os,fs,ws;split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact Top|]]]]]]]].
split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact W|]]]]].
split;[split;[|exact Apart]|split;[exact Unique|intros b len Own;apply Bounds;now left]].
intros r In;destruct(Members r In)as(Ready&Places);split;[exact Ready|].
intros b len d size Own Reg;exact(Places b len d size(or_introl Own)Reg).
Qed.
End QaR.

Module Qact.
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
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz QaR.
Theorem YdCh {F}(s t:state 64 F)bs tx msg fence first owns child hp a b o row tab key value ret:
Y7 s bs tx msg fence first owns ->Yo s hp ->YeT s hp child a b ->YH child ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeT t hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Fr Ac St Other Member Slot M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Sel:exists r,List.In r(old++fresh) /\YaR s(owner_record o bs tx msg)row r).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |contradiction].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;left;apply in_elt|exact Bind].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;right;apply in_elt|exact Bind]. }
destruct Sel as(r&Ir& ((_&Tab) &_));rewrite Slot in Tab;injection Tab as ->.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Aeq:a=account)by(exact(Ya7 s hp hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya7 s hp hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yx r<>Yx q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yx(old++fresh))[Yx storage](Yx account)Unique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yx(old++fresh)++[Yx account;Yx storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yx(old++fresh))[Yx storage](Yx account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yx(old++fresh))[](Yx storage)TailUnique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir. }
refine(YdCL s t hp child a b r key value ret C Fr(proj1(proj1 Group r R))_ _ Ptr Limit M T K V Run).
- rewrite Aeq;exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
- rewrite Beq;exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
Qed.
End Qact.

Module Qacu.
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
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz Qact.
Theorem YdCi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b o row tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeT s hp child a b ->YH child ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeT t hp child a b.
Proof.
exact(YdCh s t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child hp a b o row tab key value ret).
Qed.
End Qacu.

Module Qacv.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA Qad QZ QaAm QcN QQ QaI Qaco QUT QRZ QDq QeP Qaq Qkk Qbj.
Lemma YdCj {F}(s t:state 64 F)hp msg other:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
YdCH s hp msg other ->YdCH t hp msg other.
Proof.
intros Mem Dom Byte(a&b&Rows&A&B&owns&G&ND).
assert(Items:forall q,List.In q(other++[a;b]) ->YCB s q ->YCB t q).
{ intros q I Q;exact(proj2(YhG s t hp q Mem Dom Byte(conj(proj1(proj1 G q I))Q))). }
exists a,b;split.
- inversion Rows as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rb End];subst.
constructor;[|constructor;[|constructor]];unfold YaR,Yan,Yj in*;rewrite Mem,Dom;assumption.
- split;[apply Items;[apply in_or_app;right;cbn;auto|exact A]|split;[apply Items;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[apply(YkD s t hp hp owns _ G(N.le_refl _)Dom Byte);intros;now rewrite Mem|exact ND].
Qed.
Lemma YdCk {F}(s t:state 64 F)hp msg other:
Yl t=Yl s ->YdCH s hp msg other ->YdCH t hp msg other.
Proof. intro Fr;exact(YdCj s t hp msg other(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)). Qed.
End Qacv.

Module QDr.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq Qacv Qaco QcN.
End QDr.

Module Qacw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP Qbj QUT QB1 Qabh QZe Qbz QjI QhE.
Lemma YdCl {F}(s:state 64 F)hp r:
YaP s hp r ->YaP s Yz r.
Proof.
intros((Base&Width&Wide&Min&Ak&An&Ao&End&Rest) &Link).
pose proof Rest as(pos&next&live&slots&Layout&_);pose proof Layout as((_&_&Hi) &_).
exact(conj(conj Base(conj Width(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj Hi Rest))))))))Link).
Qed.
End Qacw.

Module Qte.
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
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 Qaa2 Qaa1 QaaD QlA QaaE QaaG QaaC QaaH Ql2 Qb2 QfL QlV QBI Q2O.
Definition YdCm tab ord cap(key hp:word 64)size:=
w2n key+size+7<=w2n(tab:word 64) \/ (YbYx ord cap key/\ aligned 3 key/\ w2n key+size<=w2n hp).
Lemma YdCn {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
YdCm tab ord cap key hp size ->YzG tab ord cap key size/\YoP tab hp ks ns ord cap stride key size.
Proof.
intros Lay Room Ah[Below|(After&Align&End)];pose proof Lay as((H&N&O) &K&KN&_).
- split;[right;lia|split;[apply Ybkx;lia|split;[lia|apply(Ybkz s tab ks ns ord pos size stride cap key Lay);[apply Ybkx;lia|lia]]]].
- split;[left;exact After|];unfold YbYx in After.
apply aligned_iff in Align,Ah;change(w2n key mod 8=0)in Align;change(w2n hp mod 8=0)in Ah.
assert(Cells:forall a,Ycy key size a ->w2n key<=w2n a/\w2n a+8<=w2n hp).
{ intros a(j&J& ->);rewrite(Yns key size j ltac:(pose proof(w2n_lt hp);lia)J);lia. }
split;[intros a Read;destruct(Cells a Read);split;[assumption|right;lia]|split;[lia|split;[right;lia|]]].
intros a Read;destruct(Cells a Read);unfold YvA;repeat split;right;lia.
Qed.
End Qte.

Module Qacx.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte.
Theorem YdCo {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdCm tab(array_order a)(YcZ a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdCn s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(YcZ a)key size(Qas.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd65 s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcZ a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(Yd68 s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6i s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qacx.

Module Qacy.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Q3h Qte Qbj QUT.
Theorem YdCp {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcZ a in
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
YzG tab(array_order a)cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,(w2n Yz<=w2n cell \/ (88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp)) ->
YnB base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->
YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Sep KeyFit M T K V Run base bytes cell Where Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd6v s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd66 s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Ytz in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcZ;lia).
assert(Rdy:YvD s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact Fresh|exists rt,l,g;auto]).
destruct Where as[High|(Base&Len&Top)].
*exact(YcPN s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier(Word value)key ret Rdy(proj1 Nx)ltac:(lia)ltac:(lia)MinCap Heap Floor Limit M T V K Width Run cell High).
*assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yble s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))Base Len Top Apart Run cell Own).
+exact(Yd6q s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row Sep KeyFit M T V K Width Run base bytes cell Apart Own).
Qed.
End Qacy.

Module Qacz.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP QUT QB1 Qabh QZe Qbz QjI QhE Qacw Qte Qacx Qacy Qbj.
Theorem YdCq {F}(s t:state 64 F)hp r peer child key value ret:
YaP s hp r ->YaP s hp peer ->Yav(YZ peer)r ->
YH child ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdCm(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->Yaa(memory t)child off=Yaa(memory s)child off) /\
exists stop target,w2n hp<=w2n stop/\Yx target=Yx r/\Yau target=Yau r/\
YaP t stop target/\YaP t stop peer/\Yav(YZ peer)target/\
Yav(fun b n=>b=child/\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base&Width0&Wide&Min&Ak&An&Ao&End0&pos0&z&ls&slots0&Lay0&_) &_).
destruct(YdCn s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Relative)as(Sep0&_&KeyRoom&_).
pose proof(YdCp s t hp r key value ret R Ptr Limit Sep0 ltac:(pose proof(w2n_lt hp);lia)M T K V Run)as W.
pose proof P as((PB&PW&PS&PC) &_).
assert(Pt:YaP t hp peer).
{ apply(Yep s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcA s hp _ _ _ _ PC PB PS b len Seg)as(Low&Len&Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(Yfg _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low&Hi&_);change(w2n Yz<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold Yaa;f_equal;apply(W child 280 _).
+left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(proj1(Yfg _ _)(Y7G s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YdCo s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns&ord&stop&H&Align&New)].
+pose proof(Y7G t Yz r child(proj1(YdCl t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_&_&_&Min2&Ak2&An2&Ao2&End&pos&next&live&slots&Layout&_).
pose proof Layout as((_&NR&_) &_&KN&_).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(Y7G t Yz q child(proj1(YdCl t stop q New))(proj1 Fr))as Child.
pose proof(Yd7A s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(Yqr t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qacz.

Module Qad0.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE QeP Qacw Qap Qacz Qte Q2O.
Theorem YdCr {F}(s t:state 64 F)floor hp child a b key value ret:
YeT s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->
mapped s ->Ya s(strlit "t")(Yaa(memory s)child 168) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop/\YeT t stop child target b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr KeyLow AlKey Ptr Al Lim Fit M T K V Run.
rewrite<-Pa in T.
assert(Rel:YdCm(Yx a)(array_order(table_arrays_at a))(YcZ(table_arrays_at a))key hp(Yau a)).
{ right;split;[pose proof Ra as((_&_&_&_&_&_&_&End&_) &_);unfold YbYx;lia|rewrite Wa;auto]. }
apply(Yqr s floor hp a ltac:(lia))in Ra.
apply(Yqr s floor hp b ltac:(lia))in Rb.
destruct(YdCq s t hp a b child key value ret Ra Rb Apart Fr Ptr Al Lim Rel M T K V Run)as(Keep&stop&target&Grow&Adr&Width&Updated&Peer&Sep&Child).
exists stop,target;split;[exact Grow|unfold YeT;rewrite(Keep 168 ltac:(lia)),(Keep 176 ltac:(lia)),Adr,Width].
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Updated(conj Peer(conj Sep(conj Child Cb)))))))).
Qed.
End Qad0.

Module Qun.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0 QDr QhE Qad0 Qcp Qbz.
Lemma Yit {F}(s t:state 64 F)hp child a b:
Yl t=Yl s ->YeT s hp child a b ->YeT t hp child a b.
Proof.
intros Fr(A&B&Wa&Wb&Ra&Rb&Apart&Ca&Cb);pose proof(f_equal(@memory 64 F)Fr:memory t=memory s)as Mem.
unfold YeT;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhG s t hp a Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Ra)(conj(YhG s t hp b Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem YdCs {F}(s t:state 64 F)child tab key floor hp a b ret:
mapped s ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->YeT s floor child a b ->YH child ->
w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop/\YeT t stop child target b.
Proof.
intros M K Ev(D&Slot)Rows Fr Low Ak Hp Ah Lim Fit Run.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;rewrite K in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:Yaa(memory en)child 168=tab)by(change(Yaa(memory s)child 168=tab);unfold Yaa;unfold Yj in Slot;rewrite Slot;reflexivity).
destruct(YdCr en fin floor hp child a b key(n2w 1)rv(Yit s en _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit M ltac:(rewrite Addr;reflexivity)eq_refl eq_refl SetCall)as(stop&target&Span&Post).
assert(Out:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exists stop,target;exact(conj Span(Yit fin t _ _ _ _ Out Post)).
Qed.
Theorem YdCt {F}(s t:state 64 F)child tab key floor hp a b:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->YeT s floor child a b ->YH child ->
w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->evaluate(delegated_warm,s)=(None,t) ->
locals t=locals s/\exists stop target,w2n hp<=w2n stop/\YeT t stop child target b.
Proof.
intros M K Ev Slot Rows Fr Low Ak Hp Ah Lim Fit Run.
destruct(Yc1 s t None _ _ Run)as(fn&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdCs entry z child tab key floor hp a b ret M eq_refl Ev Slot(Yit s entry _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit Call)as(stop&target&Span&Post).
split;[exact Names|exists stop,target;exact(conj Span(Yit z t _ _ _ _ Outer Post))].
Qed.
End Qun.

Module Qgr.
Import Qno QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QaA QgD Qbt Qsm QcW Qaam Qacu Qbj QhE QaI Qun Qbz Qap.
Lemma Ycl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl t=Yl s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E G;pose proof G as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Gl:globals t=globals s)by(exact(f_equal(@globals 64 F)E)).
refine(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp G H _ Al(conj(N.le_refl _)Lim)_ _ _ _ _);try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Lemma YdCu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b row key name:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->YH child ->YeT s hp child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
List.In row tx_rows ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
YeT t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Member Key Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)Ts Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YdCi en fin bs pl rows n bo arr tx log builder msg fence first child hp a b transaction_fields row _ key(n2w 1)rv(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yit s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yit fin t _ _ _ _ Exit New).
Qed.
Lemma YdCv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b addr ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->YH child ->YeT s hp child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YeT t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Addr Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record block_fields bs tx msg)(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YdCi en fin bs pl rows n bo arr tx log builder msg fence first child hp a b block_fields row _ addr(n2w 1)rv(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yit s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yit fin t _ _ _ _ Exit New).
Qed.
End Qgr.

Module Qad1.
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
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE QeP Qbz Qbj Qcp Qap QSJ.
Theorem YdCw input ctxt s0 k sys dispatch en last lower bs child hp a b rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yo en hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->
w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->YH child ->
(forall f,f=168 \/f=176 ->Ygb dispatch(child+n2w f)%w) ->
YeT en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YeT last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Order(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yx r) ->YaP en hp r ->YaP last hp r).
{ intros r Low R;apply(Yep en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(YcA en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YjQ en last addr rv(YP _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->Yaa(memory last)child f=Yaa(memory en)child f).
{ intros f Fld;unfold Yaa;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(YcA en hp _ _ _ _ Rep Base Wide(Yx a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(Yd8s input ctxt s0 k dispatch en last rv nib _ D(Yn _ _ _ _ _ _ Sys Active)Site High(Order _ Fld)Nib);[change(w2n hp<=scratchStart)in Limit;lia|exact Run]. }
unfold YeT;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qad1.

Module Q6i.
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
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp QZL.
Lemma YdCx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YaU s bs tx msg fence first owns ->
(forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->
Yam s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsF&TxF&Fence&Top&First&Bs&Ts&Block&Tx&Warm& (Items&Apart) &Unique&Bounds)Cover.
apply YczU;exists hp,old,fresh,warm.
split;[exact H|split;[exact Al|split;[exact Limit|split;[exact BsF|split;[exact TxF|split;[exact Fence|split;[exact Top|split;[exact First|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[split;[|exact Apart]|]]]]]].
- intros r I;destruct(Items r I)as(R&Sep);split;[exact R|intros b len c k O Seg;exact(Sep _ _ _ _(Cover _ _ O)Seg)].
- split;[exact Unique|intros b len O;apply Bounds;now apply Cover].
Qed.
End Q6i.

Module Qad2.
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
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz.
Lemma YdCy {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
Yav owns a/\Yav owns b.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya7 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya7 s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;exact(conj(proj2(proj1 Group account Ia))(proj2(proj1 Group storage Ib))).
Qed.
End Qad2.

Module Qrn.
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
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 QSJ Qap Qbz Qgr Qun Qad1 Q6i Qa8 QgG Qbc QaI Qaq Qad2 QhE Qcp QeP Qb8 Qbj Qa5 QwC.
Lemma YdCz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YeT s floor child a b ->Ybg s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
YeT t hp child a b/\Ybg t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdCy s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&_&_&Fence&Top&First&_).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[104;112;120;168] ->i<=168)by(intros i[<-|[<-|[<-|[<-|[]]]]];lia).
assert(P:forall r,YaP s hp r ->Yav owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yep s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcA s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YU in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)child i=Yaa(memory s)child i)by(intros i I;unfold Yaa;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia]. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YeT;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !C,!M by auto;exact L.
Qed.
End Qrn.

Module Qad3.
Import QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL QjP Qacd Qiy QgH Qb7 QVa Qap Qch QbF Qacs QaA QaB QaF Qrn QaI QhE Qb8 Qgy Qd3 QG QQ Qau Qeh QbI.
Lemma YdD0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->Ybg s child msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
exists hp,YeT t hp child a b/\Ybg t child msg.
Proof.
intros G R L Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&_&Limit&_).
exists hp;apply(YdCz s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte);[intros addr Bound _;apply Heap;change(w2n hp<=scratchStart)in Limit;lia|exact Slots].
Qed.
Lemma YdD1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->Ybg s child msg ->
memaddrs t=memaddrs s ->be t=be s ->code s=Yi ->globals t=globals s ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->caller_path(Ykz "frame_start")Ycg t prepared s ->
exists hp,YeT t hp child a b/\Ybg t child msg.
Proof.
intros G R L Dom Byte C Gl Cur Fr Low Gap Path.
apply(YdD0 s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
- exact(YdCf s t rec C Gl Cur Low ltac:(pose proof(w2n_lt child);lia)Path).
- intros off O;rewrite Gl in Cur;destruct(YfH _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YTO s last rec C Cur Snap)as(_&Keep);injection Same as Mt _;unfold Yj;rewrite<-Mt;apply Keep;intro E;apply(f_equal w2n)in E.
pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdD2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec rv:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->Ybg s child msg ->
mapped s ->Ybh s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->
exists hp,YeT t hp child a b/\Ybg t child msg.
Proof.
intros G R L M Empty Ev Cur Fr Low Gap Q Run.
destruct(YdAB s t child rec rv M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YdD0 s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qad3.

Module QFG.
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
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 QSJ QwC Qap Qbz Qgr Qun Qad1 Q6i Qa8 QgG Qbc QaI Qaq Qad2 QhE Qcp QeP Qb8.
Lemma child_rows_data {F}(s t:state 64 F)hp child a b:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YeT s hp child a b ->YeT t hp child a b.
Proof.
intros Mem Dom Byte(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);unfold YeT;rewrite Mem.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(YhG s t hp a Mem Dom Byte Ra)(conj(YhG s t hp b Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Lemma YdD3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
let buf:=YE bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeT s hp child a b ->Ybg s child msg ->YH child ->Yaj bs tx ->
memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
YeT t hp child a b/\Ybg t child msg.
Proof.
intros buf G R L Fr(Lo&Hi)Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdCy s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(O:owns buf 64)by(left;apply active_key_region).
assert(P:forall r,YaP s hp r ->Yav owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yep s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep buf 64 base len O Seg);unfold YU in Sep;lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
change(w2n buf+64<=w2n tx)in Hi.
assert(KeepC:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Around;right;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Around;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeT;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
End QFG.

Module QdH.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ Qhz Qab Qa6 Qad3 QhE Qb8 Qag QFG QwC Qaq QaI Qbj Qrn.
Definition Ydb {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:=
Yam s bs pl rows n bo arr tx log builder msg fence first/\
(exists hp,YeT s hp child a b) /\Ybg s child msg.
Lemma YyL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first child a b ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
Ydb t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) &L)Keys Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&Al&Limit&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr)by(intros;apply Heap;change(w2n hp<=scratchStart)in Limit;lia).
split;[apply(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Limit));try assumption;apply Keys;cbn;auto|].
destruct(YdCz s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte(fun addr Bound _=>W addr Bound)Slots)as(Rt&Lt);split;[exists hp;exact Rt|exact Lt].
Qed.
Lemma YoB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Ydb s bs pl rows n bo arr tx log builder msg fence first child a b ->
Ydb t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros E D B L;apply(YyL s t bs pl rows n bo arr tx log builder msg fence first child a b L);try assumption.
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal fst E:memory t=memory s).
Qed.
End QdH.

Module QQC.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ Qhz Qab Qa6 Qad3 QaI QhE Qb8 QdH.
Lemma YdD4 {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first a b:
Ydr Y7C f=true ->mapped s ->YF s ev ->YH ev ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Ydb t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Ywf _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y5y ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YBA p en ev _ _ addr(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(Yz8 k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yap _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Yp5;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intros i I E;apply Ydn in E;[destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|change(dimword 64)with 18446744073709551616;lia|destruct I as[<-|[<-|[<-|[<-|[]]]]];reflexivity].
Qed.
Lemma YdD5 {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YF s ev ->YH ev ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
Ydb t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCi s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YEq s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YOG s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YCi s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read);now rewrite(proj1(YEq s t ev sp rv Ev Read Run)).
+now rewrite(f_equal snd(YOG s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Yp5;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intro E;destruct O as[->| ->];apply Ydn in E;[discriminate|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Qed.
End QQC.

Module Qad4.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD.
Import Parameters.
Import QaF Qhz QRl QPs QpC.
Definition YdD6(ev addr:word 64):=forall i,List.In i[8;16;232] ->addr<>(ev+n2w i)%w.
Definition YdD7 {F}(s t:state 64 F)(ev top:word 64):=forall addr,w2n top<=w2n addr ->YdD6 ev addr ->memory t addr=memory s addr.
Lemma YdD8 {F}(s t:state 64 F)ev ns sp cap top:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=w2n top ->evaluate(YbUD,s)=(None,t) ->YdD7 s t ev top/\YF t ev/\Yj t ev 8=panSem.Word ns/\locals t=locals s/\Yj t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya4 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Base&Size).
destruct(Qgv.copy_call_range s u(Var Local(strlit "ns")) (Yba(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUF _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt top);lia)Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAF YbUC eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbH _ _ _ _ _ _(Ydx u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybj _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybj _ _ _ _ Size)as(Lt&Gt).
split;[intros a Bound Away;rewrite Z,B by(apply Away;cbn;auto);apply Around;right;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Ydn in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YdD9 {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(YbUH,s)=(None,t) ->YdD7 s t ev top/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yj t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUF _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyT bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yp4 bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YdD8 x z ev ns sp capacity top Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcQ;cbn[locals set_locals];rewrite Loc;apply YbUJ|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Bound Away;change(memory z a=memory s a);rewrite(Copy a Bound Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qad4.

Module QpU.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD.
Import Parameters.
Import QaF Qhz QRl QPs QpC QVu QGi QI8 Qkr QcK QdB Qah QbX Qad4.
Lemma YdDA {F} (s t:state 64 F)ev sp cap fp top:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(YbUP,s)=(None,t) ->YdD7 s t ev top/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*Yy9 cap<=w2n top/\Yj t ev 232=panSem.Word(n2w(Yy9 cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUP evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUO YbUH,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUO YbUH,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya4 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUQ x y size eq_refl Fit Clamp)as Y.
set(n:=Yy9 cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yy9;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yy9;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(YdD9 y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yy9;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a BoundA Away;change(memory u a=memory s a);rewrite(Keep a BoundA Away);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUJ|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YdDB {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdD7 s t ev top/\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yy9 cap)) /\scratchStart<=w2n base/\w2n base+32*Yy9 cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUT YbUU,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUT,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUV y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yio YbUP eq_refl y v _ R). }
rename Body into After.
destruct(YdDA y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbUV y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUW mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YQ _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Yba(strlit "ev")8)=Some(ValWord ns))by(apply(YeI mid ev 8 ns Em);[apply(Ycf mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a BoundA Away;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(YdAE mid v ev ns sp ret Em Read Sm ltac:(unfold Yy9 in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a BoundA Away)|right;unfold Yy9 in Span;lia|apply Away;cbn;auto].
- intro Top;assert(Sz:w2n(n2w(Yy9 cap):word 64)=Yy9 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yy9;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbUS mid v ev ns sp(n2w(Yy9 cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yy9;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
End QpU.

Module QSo.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6.
Lemma YdDC {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
Ydb t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,i=168 \/i=176 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=168 \/i=176 ->YdD6 ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply Ydn in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
{ intros k In;exact(globals_check_sound k _(YvW k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all:destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yp5;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(YdAO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QSo.

Module QdX.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg.
Definition YgT {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:=
Ya3 s ev rec/\Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma Yil {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yl t=Yl s ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Frame(Stack&G).
assert(E:Yy t=Yy s)by(change(Yy(Yl t)=Yy(Yl s));now rewrite Frame).
split;[exact(YhZ s t ev rec E Stack)|apply(YoB s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E);[exact(f_equal(@memaddrs _ _)Frame)|exact(f_equal(@be _ _)Frame)|exact G]].
Qed.
Lemma YdDD {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros E D B(Stack&G);split;[exact(YhZ s t ev rec E Stack)|exact(YoB s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G)].
Qed.
Lemma Ysc {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(stmt,s)=(r,t) ->YaW r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdD4 x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdD5(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdDC(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
End QdX.

Module Qad5.
Import QSH QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL Qacd Qiy Qace QVa Qb7 QjP Q8d Qeh QYo QaH Qbn Qf4 Qap QnO Qd3 QbZ QbF Qdh Qbp Qah QaF Qad3 QaI QhE Qb8 QdH QdB.
Lemma YdDE {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->Ydb t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,YeC ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Yd0d s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k helpers _(Ymy,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qad5.

Module Q8H.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg.
Theorem YdDF {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first a b:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->YgT z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(YA,s)=(None,t) ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Yil z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yil z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(Yil u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdDE entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YdDG {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first a b:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(YA,s)=(None,t) ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yk4 _ _ _ Path(Ya0 s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ysc leaf(Ya0 s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr(Yil s(Ya0 s op)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q8H.

Module Qad6.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq.
Lemma YdDH {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first account storage:
YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YLh a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qad6.

Module Qad7.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qc0 Qbn Qad6 QdX.
Lemma YdDI {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Yba(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycf s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Yba(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Yba(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Yba(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCR(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCT s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCS base sp i);set(pb:=YdCS base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCR(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCT s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRf _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRf _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCU base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCU base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdDH s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (Yil s s6 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)WriteA)as Lu.
destruct(Ybj _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdDH u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(Yil z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qad7.

Module Qad8.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Yba(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import QdX Qad7.
Lemma YdDJ {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(swap_call,s)=(r,t) ->YaW r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yil u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdDI en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdDK {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "item")item ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhE _ _ _ _ Charge);exact Item).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Yil x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdDJ x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdDJ x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ysc swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End Qad8.

Module Qad9.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8.
Theorem YdDL {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YPn,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YH0 s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yo;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdCz s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(Ysc YQu u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdDD z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qad9.

Module QadA.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVA n)].
Import QdX Qad9 QGQ.
Lemma YdDM {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ysc(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ysc(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
exact(YdDL u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage(YQ _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem YdDN {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdDM en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A Size(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdDD u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QadA.

Module Qtn.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.


Definition YdDO b:= ((144<=?b) && (b<=?159)) ||YdCe b.
End Qtn.

Module QadB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qpr QU QbD.
Open Scope N_scope.
Import QaAD.
Definition YdDP(G:YbQy)(e:exp 64):bool:=match e with
|RField 0(Var Local k)=>match FLOOKUP G k with Some(Comb(One::_))=>true|_=>false end
|_=>YbR1 G e end.
Lemma YdDQ {F} G e(s:state 64 F)v:YbQz G s ->YdDP G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YdDP;destruct e;try solve[intros;eapply YbR2;eassumption].
destruct n;[|intros;eapply YbR2;eassumption].
destruct e;try solve[intros;eapply YbR2;eassumption].
destruct v0;[|intros;eapply YbR2;eassumption].
destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh as[|xs|];try discriminate;destruct xs as[|a xs];try discriminate;destruct a;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YIQ in Env;destruct(FLOOKUP(locals s)m)as[val|]eqn:Read;[|discriminate];injection Env as S.
destruct val as[w|vs|nm fs];try discriminate;destruct vs as[|w vs];try discriminate.
cbn[shape_of list.MAP]in S;injection S as Sw _.
cbn[eval]in E;rewrite Read in E;replace(0<?list.LENGTH(w::vs))with true in E by(symmetry;apply N.ltb_lt;unfold list.LENGTH;cbn;lia);change(Some w=Some v)in E;injection E as ->;exact(Ye9 _ Sw).
Qed.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint projection_store_scope(known:YbQy)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a&&projection_store_scope known a&&projection_store_scope known b
|If _ a b=>projection_store_scope known a&&projection_store_scope known b
|Dec k sh _ b=>projection_store_scope(known|+ (k,sh))b
|DecCall k sh f _ b=>allow f&&projection_store_scope(known|+ (k,sh))b
|Store a e=>negb(mark p) ||YdDP known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YdDR {F} p:forall known,projection_store_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YbQz known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya2 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;
cbn[projection_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Yfb;eassumption|apply(YbR0 _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YdDQ _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply Yfb;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _(Yfb _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply Yfb;eassumption|eapply YbR0;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End QadB.

Module QadC.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq.
Lemma YdDS {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first account storage:
YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLh a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YyL s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite !Off by lia;lia.
Qed.
End QadC.

Module QXx.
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
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2.
Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaves:forall q,leaf q=true ->YdW root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcE root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YdDT p:YeR leaf allow p=true ->YdW root start P p.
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
- intros q Pass x r t At L E Flow;destruct(Run q x r t At E)as(D&B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q Pass x r t At Px E Flow)(conj D(conj B eq_refl))).
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QXx.

Module QadD.
Import Qar.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdP Qbg Qas QdX QXx.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(a b:table_instance).
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma YdDU:
mapped start ->YH ev ->
forall site f args,YcH f=true ->YN site f args ->YcE root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdD4 x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdD5(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdDC(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YdDV(leaf:prog 64->bool)fuel:
mapped start ->YH ev ->
(forall p,leaf p=true ->YdW root start P p) ->
forall p,YeR(fun q=>leaf q||Yef(effect_function YcH fuel)q)
(YEy(effect_function YcH fuel))p=true ->YdW root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YdDT root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Ysc q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YoW root start P T YcH(YdDU M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End QadD.

Module Q6j.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydr(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaG jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeR(fun q=>jump_dest_write q||Yef(effect_function YcH 2)q)(YEy(effect_function YcH 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfn(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Theorem YdDW {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(jump_body conditional,s)=(r,t) ->YaW r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow.
refine(YdDV _ s ev rec bs pl rows n bo arr tx log builder msg fence first a b jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YdDS x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first a b Fr(Ydx x _ ev 0 Ev)_ Live E).
exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Q6j.

Module Qwk.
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
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qii QBN QII Qdy Qae Qk4 QlJ QJe QqB Qqi QaFW QBz QaFb QaFi QaFh QaAj Qbg.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Definition YdDX:prog 64:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition YdDY:prog 64:=match YdDX with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition YdDZ:prog 64:=match YdDY with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YdDa {F} (s t:state 64 F)hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(YdDX,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOn).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMe _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdT entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdDb {F} (s t:state 64 F)dst mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(YdDY,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)32/\
evaluate(YdDZ,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdDY with Seq ?p ?q=>destruct(Ydq p q s t ret(fun a b w R=>Ymh p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVI s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbQ 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydq p q entry z ret(fun a b w R=>Ymh p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVK entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdDc {F} (s t:state 64 F)hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(YdDX,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap E;destruct(YbtX _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOn).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMe _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(YbtX _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdT entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.

Lemma YdDd {F} (s t:state 64 F)dst mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(YdDY,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)32/\
evaluate(YdDZ,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yy t=Yy z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdDY with Seq ?p ?q=>destruct(YbtY(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVI s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbtX _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbQ 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YbtY(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVK entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qwk.

Module QadE.
Import Base Classical.
Import panLang.
Import QdP.
Section Nodes.
Variable leaf:prog 64->bool.
Variable callee:funname->bool.
Lemma YdDe p:leaf p=true ->YeR leaf callee p=true.
Proof. intros H;destruct p;cbn[YeR];now rewrite H. Qed.
Lemma YdDf k sh f args q:callee f=true ->YeR leaf callee q=true ->YeR leaf callee(DecCall k sh f args q)=true.
Proof. intros F Q;cbn[YeR];destruct(leaf _);[reflexivity|now rewrite F,Q]. Qed.
Lemma YdDg p q:YeR leaf callee p=true ->YeR leaf callee q=true ->YeR leaf callee(Seq p q)=true.
Proof. intros P Q;cbn[YeR];destruct(leaf _);[reflexivity|now rewrite P,Q]. Qed.
Lemma YdDh k sh e q:YeR leaf callee q=true ->YeR leaf callee(Dec k sh e q)=true.
Proof. intros Q;cbn[YeR];now destruct(leaf _). Qed.
End Nodes.
End QadE.

Module QadF.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8 Qwk.
Example calldata_end_checked:Yef(effect_function YcH 2)YdDZ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdDi {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YH ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YdDX,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDa s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDc s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDb x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDd x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YH0 s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yo;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdCz s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(Ysc YdDZ u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdDD z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QadF.

Module QadG.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8 Qwk Qa0 QadE QadD QadF QRl QdP Ql5.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdDX)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yef(effect_function YcH 2)p.
Local Definition data_call:=YEy(effect_function YcH 2).
Lemma calldata_load_checked:YeR data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdDf;[vm_compute;reflexivity|apply YdDg].
- apply YdDe;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdDh,YdDf;[vm_compute;reflexivity|].
change(YeR data_leaf data_call YdDX=true);apply YdDe;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdDX,s)<>(None,t).
Proof.
intro E;unfold YdDX in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUI _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya4 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUI _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yaoy p eq_refl u z3 E4)end.
Qed.
Theorem YdDj {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaW r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in*.
refine(YdDV prog s ev rec bs pl rows n bo arr tx log builder msg fence first a b chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YdDi x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first a b(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End QadG.

Module QadH.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8.
Lemma YdDk {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->
YgT z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(Yk4 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yld in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Yil u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Yil u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QadH.

Module QIf.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm QdX Q8H Qad8 QadA Qtn.
Theorem YdDl {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCY b Range)as L.
unfold QQ8.routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCa(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCa;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCc b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdDK en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdDD u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem YdDm {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first account storage:
YdDO b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(YA,s)=(None,t) ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold YdDO,YdCe in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A&B);apply N.leb_le in A,B.
apply(YdDF s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdDl b(Ya0 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yil s(Ya0 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(YdDG s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
apply(YdDF s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdDN b(Ya0 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yil s(Ya0 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
Qed.
End QIf.

Module QadI.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Q6j QadG QadH QIf Qtn.
Definition YdDn b:=((b=?53) ||(b=?86) ||(b=?87))%bool.
Definition YdDo b:=YdDn b||YdDO b.
Theorem YdDp {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first a st:
YdDo b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a st ->
evaluate(YA,s)=(None,t) ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a st.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(YdDm s t ev rec b bs pl rows n bo arr tx log builder msg fence first a st Old Fetch M Fr Low Gap Live Call)].
apply(YdDF s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya0 s(n2w b))in*.
pose proof(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
unfold YdDn in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(YdDk en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDj entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yil en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdDk en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDW false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yil en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdDk en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDW true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yil en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End QadI.

Module QIK.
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
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm QdX Q8H Qad8 QadA Qtn QRR QadI.
Definition YdDq {F}(s:state 64 F)(op:word 8):=
YdDo(w2n op)=true \/(YdAY(w2w op)=true/\eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem YdDr {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first account storage:
YdDq s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(YA,s)=(None,t) ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros[Static|(Pop&Empty)]Fetch M Fr Low Gap Live Call;[exact(YdDp s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)|].
apply(YdDF s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya0 s(w2w op))in*.
pose proof(proj2(YdAZ en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(Yil s z ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq Live).
Qed.
End QIK.

Module QadJ.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx.
Lemma YdDs {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof.
intros At E;destruct(YbLr _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YdDt {F} (s t:state 64 F)child rec parent previous kind msg ret:
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
YiQ s rec parent previous kind msg -> (forall en:state 64 F,reached finish_body s Ycr en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->
YeW Ycr en(rec+n2w 8)%w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YdDs _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YdDs _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YdDs _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YdDs _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YEn st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YdDs _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>
change q with Ycr in Body';
destruct(Ydq Ycr rest entry _ _(YbM8 _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylt(strlit "rec")Ycr eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylt(strlit "parent")Ycr eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(YgR Ycr entry(rec+n2w 8)%w Code(ParentSlot entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (Ycr,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXZ _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEn pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(Yb6E st last _(eq_trans Cm Code)Body')as(Gev&Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QadJ.

Module QoR.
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
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QNZ QIe QnV Qjo QmT Qc4 QiN Qep QhB QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf.
Definition YdDu {F} root(start z t:state 64 F)exn:=exists h last,
reached root start Yw5 h/\Yl h=Yl z/\FLOOKUP(locals h)(strlit "err2")=Some exn/\
evaluate(Yw5,h)=(None,last) /\Yl t=Yl last.
Lemma YdDv {F} root(start s t:state 64 F):code s=Yi ->reached root start YHC s ->evaluate(YHC,s)=(None,t) ->
exists en,reached root start finish_body en/\Yl en=Yl s/\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdDu root start z t exn)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YHC evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[reflexivity|]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as<-];left;exists v,u;auto.
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_&&_)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in*;exists h,t.
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Lemma YdDw {F} (s t:state 64 F):code s=Yi ->eval s(Yba(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(Qd1.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Clean Run;destruct(YbC _ _ _ _ _ Run I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YaN YI(Yh guestFn_frame_epilogue)st)as(j&W);
exact(proj1(YapB st z rv j Clean Body W))end.
Qed.
End QoR.

Module QadK.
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
Definition YdDx:=match Yj0 with Seq _ q=>q|_=>panLang.Skip end.
Definition YxC:=match YdDx with Seq _ q=>q|_=>panLang.Skip end.
Definition journal_call:prog 64:=Call(Some(None,None))(strlit "state_restore")[Var Local(strlit "prep_snapshot")].
Example cleanup_order:Yj0=Seq Ybpg YdDx/\YdDx=Seq journal_call YxC.
Proof. split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YdDy {F}(s t:state 64 F)ret:
evaluate(Yj0,s)=(Some(panSem.Return ret),t) ->
reached Yj0 s YdDx s/\evaluate(YdDx,s)=(Some(panSem.Return ret),t).
Proof.
intros Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybpg,s))as[[r|]mid]eqn:Gate.
{ injection Run as -> ->;exfalso;exact(@YL3 F(fun _=>false)(fun _=>False)
ltac:(intros e Bad;discriminate Bad)Ybpg eq_refl s t ret Gate). }
assert(Mid:mid=s).
{ pose proof Gate as G;change(evaluate(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybpf panLang.Skip,s)=(None,mid))in G.
rewrite evaluate_eqn in G;cbn[evaluate_body]in G;destruct(eval s _)as[[[w]| |]|]in G;try discriminate G.
destruct(negb _)in G;[|rewrite(evaluate_eqn panLang.Skip)in G;now injection G].
match type of G with evaluate(?p,?u)=_=>let body:=eval hnf in p in change(evaluate(body,u)=(None,mid))in G end.
do 4(lazymatch type of G with evaluate(Seq ?first ?tail,?st)=_=>rewrite(evaluate_eqn(Seq first tail)st)in G;cbn[evaluate_body]in G;rewrite fix_clock_evaluate in G;
destruct(evaluate(first,st))as[[?|]?]in G;[discriminate G|]end).
rewrite(evaluate_eqn(Raise _ _))in G;cbn[evaluate_body]in G.
destruct(FLOOKUP _ _)in G;try discriminate G;destruct(eval _ _)in G;try discriminate G;destruct(_&&_)%bool in G;discriminate G. }
subst mid;split;[rewrite(proj1 cleanup_order);eapply reached_child;[apply reached_root|apply seq_right_run;exact Gate]|exact Run].
Qed.
End QadK.

Module QadL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Parameters.
Import QG QT QN QJ Qaf QbE QaEz QaYS QadK Qdk QaL QQ QaM Qai QbH Qam QbD QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YdDz {F}(h t:state 64 F)ret:
evaluate(Yj0,h)=(Some(panSem.Return ret),t) ->exists err,Ya h(strlit "perr")err.
Proof.
intro Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Ybpg)in Run.
change Ybpg with(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybpf panLang.Skip)in Run.
cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals h)(strlit "perr"))as[[[w]| |]|]eqn:P;[exists w;exact P|..].
all:discriminate Run.
Qed.
Theorem YdE0 {F}(start h:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
exists msg bank,Ya h(strlit "msg")msg/\w2n msg+176<=scratchStart/\Ya h(strlit "prep_reservoir")bank.
Proof.
intros M Base Prior Saved At Time;pose proof(proj1 M)as C.
destruct checked_child_restore_parents as(_&_&_&H0&H1&H2&H3&H4&_).
destruct(Yki _ _ _ _ _ H0 C At eq_refl)as(u&P0&E0).
destruct(Yki _ _ _ _ _ H1 C P0 eq_refl)as(v&P1&E1).
destruct(Yki _ _ _ _ _ H2 C P1 eq_refl)as(z&P2&E2).
destruct(Yki _ _ _ _ _ H3 C P2 eq_refl)as(y&P3&E3).
destruct(Yki _ _ _ _ _ H4 C P3 eq_refl)as(x&P4&E4).
pose proof(YAD _ _ _ _ E0);pose proof(YAD _ _ _ _ E1);pose proof(YAD _ _ _ _ E2);
pose proof(YAD _ _ _ _ E3);pose proof(YAD _ _ _ _ E4).
destruct(Ycwn start x lower M Base Prior Saved P4 ltac:(lia))as(msg&Msg&Ext).
assert(My:Ya y(strlit "msg")msg)by(inversion E4;subst;exact Msg).
assert(Mz:Ya z(strlit "msg")msg).
{ unfold Y8l in E3;inversion E3;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9z,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P3)Fn L)as Bad;discriminate Bad end.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact My. }
assert(V:Ya v(strlit "msg")msg/\exists bank,Ya v(strlit "prep_reservoir")bank).
{ unfold YbA5 in E2;inversion E2;subst.
match goal with H:One=shape_of ?w|- _=>destruct(Ye9 w(eq_sym H))as[b ->]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Mz|eexists;reflexivity]. }
destruct V as(Mv&bank&Bank).
assert(U:Ya u(strlit "msg")msg/\Ya u(strlit "prep_reservoir")bank).
{ unfold YbA4 in E1;inversion E1;subst;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
unfold YI9 in E0;inversion E0;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P0)Fn L)as Bad;discriminate Bad end.
- exists msg,bank;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct U;auto.
Qed.
End QadL.

Module QadM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi3 QdQ QaF QadK Qam Qak QaK QaG QaO QaB Qay Qr6 QJ Qaf QfF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YH child ->YlX s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->YlX t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbH _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Definition YdE1:prog 64:=Call(Some(None,None))(strlit "refill_frame_state_gas")[].
Definition YdE2:prog 64:=Call(Some(None,None))(strlit "frame_halt")[Var Local(strlit "perr")].
Lemma YdE3 {F}(s t:state 64 F)child:
mapped s ->YH child ->YF s child ->YlX s child ->
evaluate(YdE1,s)=(None,t) ->locals t=locals s/\YF t child/\YlX t child.
Proof.
intros M Fr Ev Pack Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
split;[reflexivity|exact(Yd0Y(set_locals ls(dec_clock s))mid child v M Fr Ev Pack Body)].
Qed.
Lemma YdE4 {F}(s t:state 64 F)child err:
mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->YlX s child ->
evaluate(YdE2,s)=(None,t) ->YlX t child.
Proof.
intros M Fr Ev Err Pack Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?en)=_=>eapply(Yd0Z en mid child err v)end;[exact M|exact Fr|exact Ev|reflexivity|exact Pack|exact Body].
Qed.
Definition YdE5:=match YxC with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem YdE6 {F}(s t:state 64 F)child msg bank err ret:
mapped s ->YH child ->YF s child ->YlX s child ->
Ya s(strlit "msg")msg ->w2n msg+56<=w2n child ->
Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
evaluate(YxC,s)=(Some(panSem.Return ret),t) ->YlX t child.
Proof.
intros M Fr Ev Pack Msg Gap Bank Err Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfn(strlit "ev")200)(Const(n2w 0)))(Seq YdE1(Seq YdE2 YdE5))),s)=
(Some(panSem.Return ret),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl End)as(last&Halt&Restore)end.
pose proof Fr as(_&Fit&_);change(w2n child+280<=2965299200)in Fit.
assert(Pu:YlX u child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pack|exact(Ybd s _ msg(n2w 48)Msg)|exact(Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))| |exact First].
intros a[->| ->]Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ybj _ _ _ _ First)as(Lu&Gu),(Ybj _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Py:YlX y child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pu|exact(Ydx u _ child 200 Eu)|exact(eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))| |exact Second].
intros a H;exact(Yd0X child(n2w 0)(n2w 0)a 200 Fr H ltac:(lia)). }
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YdE3 y z child My Fr Ey Py Refill)as(Lz&Ez&Pz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YdE4 z last child err(YQ _ _ _ _ Refill My)Fr Ez Er Pz Halt)as Final.
assert(Keep:forall a,memory t a=memory last a).
{ intros a.
exact(YbkD YdE5 last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdE5 eq_refl _ _ _(reached_root _ _)Restore Logic.I). }
destruct Final as(sp&fp&X&Y&Bound&Al&Safe);exists sp,fp;unfold Yj in*;rewrite !Keep;auto.
Qed.
End QadM.

Module QadN.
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
Import QG QiS QadK QBD QkU QaD Qdh Qbv Qg7 Qabt QgH QadL QadM Qaj Qai QbH Qab QA4 Qav QjW QQ.
Import lemmas.
Local Opaque evaluate Yi.
Lemma YdE7 {F}(s t:state 64 F)ret:
FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)(strlit "journal_n") ->
evaluate(Yd3e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YFB(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YFB in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in*.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(YapJ s w G n)as(snap&size&L&Q&Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite<-Sync,L in Q;injection Q as<-;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YdE8 {F}(s t:state 64 F):
code s=Yi ->Yz0 s ->evaluate(journal_call,s)=(None,t) ->
Yl t=Yl s/\locals t=locals s.
Proof.
intros C Sync Call;destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "prep_snapshot"))as[val|]eqn:V in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3e,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdE7 en z rv);[change(Some val=FLOOKUP(globals s)(strlit "journal_n"));unfold Yz0 in Sync;rewrite<-Sync;exact(eq_sym V)|exact Body])end.
subst z;split;reflexivity.
Qed.
Theorem YdE9 {F}(start h t:state 64 F)lower child:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->opened_child_layout h child ->YlX h child ->
Yz0 h ->evaluate(Yj0,h)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->YlX t child.
Proof.
intros M Base Prior Saved At Layout Packet Sync Run Time;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdE0 start h lower M Base Prior Saved At ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(msg&bank&Msg&Ext&Bank).
destruct(YdDz h t _ Run)as(err&Err).
destruct(YdDy h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxC h t _ eq_refl End)as(u&Call&Rest).
destruct(YdE8 h u C Sync Call)as(Frame&Local).
assert(U:reached Yj0 h YxC u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Call]).
apply(YdE6 u t child msg bank err(ValWord child) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At U))(proj1 Layout)).
- change(YF(Yl u)child);rewrite Frame;exact(proj1(proj2 Layout)).
- change(YlX(Yl u)child);rewrite Frame;exact Packet.
- unfold Ya;rewrite Local;exact Msg.
- destruct Layout as((Floor&_) &_);lia.
- unfold Ya;rewrite Local;exact Bank.
- unfold Ya;rewrite Local;exact Err.
- exact Rest.
Qed.
End QadN.

Module Qwb.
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
Import QG QiS QadK QBD QkU QaD Qdh Qbv Qg7 Qabt QgH QadL QadM Qaj Qai QbH Qab QA4 Qav QjW QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import QadN QoR Qd1 Qaw QaZ Qak.
Lemma YdEA {F}(s t:state 64 F)arg w:
code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Call;destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3e,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdE7 en z rv);[exact(eq_sym Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma YdEB {F}(s t:state 64 F)w:
code s=Yi ->eval s(Yba(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Qd1.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydq _ _ _ _ _(fun x y v H=>Yio p eq_refl x y _ H)Body)as(mid&Choose&End)end.
assert(Same:Yl mid=Yl en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YdEA en mid(Yba(strlit "cur_cont")24)w C A Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;exact Same.
Qed.
End Qwb.
