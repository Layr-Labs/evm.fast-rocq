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
Module QacY.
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
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW.
Theorem Yd9i input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Ydf gate child msg ->evaluate(Yfl,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YSe start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8w input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd9h en post z child msg Me Ev Cells Link(Yn _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yj end_arm msg 168=Word(n2w 1))by(change(Yj(Yl end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yj;rewrite(Finish end_arm(Yn _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End QacY.
Module QacZ.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QaEv QaEw QaF Qjx Qi0 QaMv Qbl Qabw.
Import asm.
Import QKN QbJ QaB.
Import panLang.
Import QWJ QCe QZ8 QiH Qac6 QacD Qae Qc0 Qad Qa2 Qab QK5 Q6W Qap QacF QaEx QaAa Qkx Qai QQ Qaw Qa5t Qi0 QaV.
Import QacG Qga QVq QBc QaG Qabw QacW QacE QacI.
Lemma Yd9j {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdT ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->reached YaI en(Store a e)s ->YbRL a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRL in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd9b en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRH a e Frame)as(i&Inside& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(Yfs(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdC s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YCn _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Lemma Yd9k child msg:YdT child ->YH child ->w2n msg+176<=scratchStart ->
(forall i,List.In i[104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\
(forall i,List.In i[48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma Yd9l {F}(en:state 64 F)child msg:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->forall initial p,Y1g p=true ->forall s r t,reached YaI en p s ->YmB(child+n2w 112)%w initial s ->evaluate(p,s)=(r,t) ->YmB(child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(Yw5 _ _ _ _(Ydq _(@Yhb _)p Pure s t r(YP _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(Yd9k child msg Cells Fr Size)as(Msg&Frame).
unfold YmB in*;rewrite(Yd9j en s t child msg(child+n2w 112)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma Yd9m {F}(en s t:state 64 F)child msg rv:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->Yge en(child+n2w 112)%w ->reached YaI en YfD s ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->Yj t child 112=Yj s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:Yd0 YaI en(YmB(child+n2w 112)%w(Yj s child 112))YfD).
{ refine(Yyp _ _ _(Yw5 _ _)Y1g _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(Yd9l en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbqO en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Yd9n {F}(en s t:state 64 F)child msg:mapped en ->YF en child ->YdT child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->reached YaI en Yoa s ->evaluate(Yoa,s)=(None,t) ->Yj t child 112=Yj s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:Yd0 YaI en(YmB(child+n2w 112)%w(Yj s child 112))Yoa).
{ refine(Yyp _ _ _(Yw5 _ _)Y1g _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(Yd9l en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QacZ.
Module Qaca.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq Qaao QI7 Q68.
Theorem Yd9o {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaT t bs tx msg fence first owns/\
forall a,YHy owns a ->memory t a=memory s a.
Proof.
intros M K Ev(D&Slot)MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Yc5 s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaD warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Ygp 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
set(row:=Build_record_table 152 20 24 4).
destruct(Yd51 setter_entry fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv Bs Tx Fam G(or_introl eq_refl)MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaT(Yl t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a[(b&len&O&Cell)|High];change(memory(Yl t)a=memory s a);rewrite Outer,EndFrame,Inner.
+exact(Keep b len a O Cell).
+exact(Yd5I setter_entry fin tab key(n2w 1)rv M eq_refl eq_refl eq_refl(Yd5J setter_entry bs tx msg fence first owns warm_fields row tab G(or_introl eq_refl)MsgSlot)SetCall a High).
Qed.
End Qaca.
Module Qacb.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QaQ QcC QqE Qly QaB QhO QcY QacA Qaca QI7 Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qap Qac7 Qabx QWJ.
Theorem Yd9p {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\forall a,YHy owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root Ykt copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBG _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yi guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8J c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YD7,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaT mid bs tx msg fence first owns).
{ refine(YHE copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8e mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya3 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8e mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd9o paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qacb.
Module Qacc.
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
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH QacA Qac1 QacH QZC QTi Qga QCP.
Theorem Yd9q input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaT warmed bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\YaT post bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory post a=memory warmed a) /\
(forall a,YNU start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd9V input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
Theorem Yd9r input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yah base key stop in
YaT warmed bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\YaT post bs tx msg fence first owns/\forall a,Ykz dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(Yd9q input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first
D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End Qacc.
Module Qacd.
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
Import QgN QFI QsV QiQ QZh QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QKN QacX QacW Qi0 QI7 QaF QacZ Qacb Qacc QOW QTi Qbb.
Theorem Yd9s input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->reached YaI en Yfl gate ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdT child ->YH child ->Yj en child 112=Word msg ->YcW gate bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 112)%w ->Ydf gate child msg ->evaluate(Yfl,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136/\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YSe start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykz en msg x/\Ykz en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en YfD u ->evaluate(YfD,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd9m en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YHv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfl gate YfD end_arm/\evaluate(YfD,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9r input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd9n en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykz en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YSg en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qacd.
Module Qace.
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
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QbF Qac5 QWJ Qac6 QCe QgH Qac1 Qga QFj QZ Qbl Qky QacB Q5P QacE QacG QacA QacH QbY Qap Qjz QZ8 QacI QZC QTi Q6s QMr QB1 QKN Q9b Qcc QBc Qabw Qnm Qi0 QacY Qacd.
Theorem Yd9t input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->YcW en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->Yge en(child+n2w 112)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->Yj ended child 112=panSem.Word msg/\Yj ended msg 136=Yj en msg 136/\(Yj ended msg 168=panSem.Word(n2w 1) \/Yj ended msg 104=Yj en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YEq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy false rv,last))in Eval.
destruct(YEN false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcW ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycz ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9W input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfl gate/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfl gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfl,gate)=(Ydy false rv,z) /\Yl end_post=Yl z).
{ exact(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcW gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split;[rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd9s input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(Yd9i input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)child 112=panSem.Word msg/\Yj(Yl ended)msg 136=Yj en msg 136/\(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/Yj(Yl ended)msg 104=Yj en msg 104));rewrite Final,Exit,Z;change(Yj z child 112=panSem.Word msg/\Yj z msg 136=Yj en msg 136/\(Yj z msg 168=panSem.Word(n2w 1) \/Yj z msg 104=Yj en msg 104)).
all:rewrite Child,Flag;split;[unfold Yj;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yj;apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yj;rewrite Same;[apply Obs;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yz)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Qace.
Module Qacf.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF Qace.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
End Qacf.
Module QVF.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import Qjx Qi0 QaMv Qabw QUh QiV.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QgP QJm QcZ Qab QNd QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qe2 Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QCb QSV QAl QPW QaYU QacL Qg2 Qcf QgE Qaa Qae Qbf Qad QAI QaA Qbg Qw3 QbC QaF.
Theorem Yd9u input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwt start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd9J op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&Gap& (Room&_) &_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);split;[exact R|split;lia].
Qed.
Theorem Yd9v input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkG "frame_start")Yce u prepared s ->YcW s bs pl rows n bo arr tx log builder msg fence first ->globals u=globals s/\YcW u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybda start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9u input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMT en s(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfJ _ _ _ _ _ Path)as(last&E&Data).
destruct(YUq s last rec(YP _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd4v s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold Yo in*;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(YbD _ _ _ _(YSF _ _ _ _ _ Path _ _(reached_root prepared s))).
- exact(Qbg.reached_byte_order _ _ _ _(YSF _ _ _ _ _ Path _ _(reached_root prepared s))).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia.
Qed.
End QVF.
Module Qiz.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import Qjx Qi0 QaMv Qabw QUh QiV.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QgP QJm QcZ Qab QNd QhO QQB QaA8 QjO Qax Qbj QaO Qbw Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QSV QAl QPW QaYU QacL Qg2 Qcf Qaa Qae Qbf Qad QAI QaA Qbg Qw3 QbC QaF Qe9 QaL QVF Qap QCb Qe2 QZ Qgp QgE.
Theorem Yd9w input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YF s child/\YH child/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwt start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQI op)by(exists fp,sp;auto 7).
destruct(YbQJ op z ret(YP _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
destruct(Yd9J op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&Ret' &Ev' &Rc&Gap&_&_&Low&_).
rewrite Ret in Ret';injection Ret' as<-.
exists c,rec;unfold YF;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
Theorem YWD input ctxt s0 k lower u child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce u ->lower<=clock u ->YF u child ->exists rec,YH child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbdZ start u C Site)as(post&z&T&Ready&Store&Eq&_).
destruct(Ybda start post C Ready)as(x&en&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Yd9w input ctxt s0 k lower en D U P At ltac:(lia))as(c&rec&E&Fr&R&Low&Gap).
destruct(Ybl _ _ _ _ Store)as(_&G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(YMT en post(YP _ _ C _ _ At)Run)as Keys.
unfold YF in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as<-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qiz.
Module Qacg.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK QjF Qacf Qiz QgE Qb4 QVF Qap QaF Qcf.
Theorem Yd9x {F}(prior post u:state 64 F)child msg rec:code post=Yh ->globals u=globals post ->YH child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->caller_path(YkG "frame_start")Yce u prepared post ->dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path(Link&Flag&Code).
rewrite G in Cur;destruct(YfJ _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YUq post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->Yj u msg i=Yj post msg i).
{ intros i I;unfold Yj;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(K:Yj u child 112=Yj post child 112).
{ unfold Yj;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End Qacg.
Module Qach.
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
Import QT QN QU QaY Qak Qaw QdG QGz Qah QaO.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yd9y:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match YuR with If g _ _=>g|_=>Const(n2w 0)end.
Lemma Yd9z {F}(s:state 64 F):FLOOKUP(locals s)(strlit "a")=Some YJi ->evaluate(Yi guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold Yi;cbn[guestFn_u256_is_zero body].
lazymatch goal with|-evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.
rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem YdA0 {F}(s:state 64 F):code s=Yh ->eval s transfer_guard=Some(ValWord(n2w 1)) ->eval s Yd9y=Some YJi ->exists t,evaluate(YuR,s)=((if clock s=?0 then Some TimeOut else None),t) /\
Yy t=Yy s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn[YuR prologue Yi guestFn_frame_prologue body evaluate_body].
change(eval s _)with(eval s transfer_guard);rewrite G;cbn[word_cmp ValWord].
rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];unfold Yd9y,increment in V;rewrite V.
assert(Shape:bool_decide(Comb[One;One;One;One]=shape_of YJi)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn[evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn[option.OPTION_BIND].
unfold lookup_code;cbn[code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn[option.OPTION_BIND].
lazymatch goal with|-context[if ?test then Some(Yi guestFn_u256_is_zero,_)else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yi guestFn_u256_is_zero,?en)]=>rewrite(Yd9z en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn[ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End Qach.
Module Qj4.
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
Import Qach QT QN QU QaY Qak Qaw QdG QGz Qah QaO Qde QaRL QQ QY QaRK Qgw Qgp Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YiC {F}(s:state 64 F)msg:=exists flag,Yj s msg 136=panSem.Word flag/\
(flag=n2w 0 \/mem_load(Comb[One;One;One;One]) (msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some YJi).
Lemma YdA1 {F}(s:state 64 F)msg:code s=Yh ->memaddrs s(msg+n2w 136)%w ->YiC s msg ->exists r t,evaluate(YuR,YC2 s msg)=(r,t) /\
(r=None \/r=Some TimeOut) /\Yy t=Yy s.
Proof.
intros C D(flag&Cell&Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(YC2 s msg);split;[exact(Yayp s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=YC2 s msg).
pose proof(YLf st _ _ flag(Ybe st(strlit "msg")msg(n2w 136)eq_refl)D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st Yd9y=Some YJi).
{ unfold Yd9y;cbn[eval];rewrite(Ybe st(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(YdA0 st C G V)as(t&E&Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem YdA2 {F}(s t:state 64 F)ev msg r:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->YiC s msg ->r<>Some Error ->evaluate(prologue,s)=(r,t) ->
(r=Some TimeOut/\Yy t=Yy s) \/exists mid last,evaluate(YuR,YC2 s msg)=(None,mid) /\
Ya mid(strlit "msg")msg/\Yy mid=Yy s/\
evaluate(Ykq,mid)=(r,last) /\Yy t=Yy last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(Yays s t ev msg r Ev Ptr E Good)as(D&T).
destruct(YdA1 s msg C T Quiet)as(out&mid&Prefix&Choice&Same).
pose proof(YW1 s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn[prologue Yi guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold Ya9,Yfs in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq YuR Ykq,YC2 s msg)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as<- <-;auto].
destruct(evaluate(Ykq,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(Ybi(strlit "msg")YuR eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem YdA3 {F}(s t:state 64 F)ev msg addr r:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->YiC s msg ->Yj s msg 104=panSem.Word addr ->(addr=n2w 0 \/Ycai s addr) ->r<>Some Error ->evaluate(prologue,s)=(r,t) ->Yy t=Yy s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(YdA2 s t ev msg r(proj1 M)Ev Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:Yj mid msg 104=panSem.Word addr)by(unfold Yj;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(Ycag mid last msg r Msg Ca Dispatch).
- apply(Ycam mid last msg addr r(YQ _ _ _ _ Prefix M)Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End Qj4.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8.
Lemma YdA4 {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word(n2w 0) ->evaluate(Ykq,s)=(r,t) ->Yy t=Yy s/\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(Ybe s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as<- <-;auto. }
pose proof(YLf s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as<- <-;auto.
Qed.
Import QzM QxC Qe5.
Theorem YdA5 {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yl entry=Yl s/\code entry=Yh/\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yy before=Yy z/\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err/\Yl handler=Yl z/\code handler=Yh/\evaluate(Y0C,handler)=(None,before))) /\
evaluate(Y4v,before)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yh(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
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
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y0C in B2 end.
destruct(evaluate(Y0C,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(Yiq Y0C eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Lemma YdA6 {F}(s t:state 64 F)ret:Ya s(strlit "done")(n2w 0) ->evaluate(Y4v,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros Done E;cbv[Y4v Yi guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _<-;reflexivity.
Qed.
End Qaci.
Module Qacj.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8 QaAG QW1 QUR Qe5 QaAH QaRL Ql2 QY0 Qa2f Qaci.
Lemma YdA7 {F}(s t:state 64 F)tag err:code s=Yh ->evaluate(Yi guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv[Yi guestFn_precompile_index panLang.body]in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,YaUl in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaPi,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as ->_;exact(YbNb(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(YbNb x eq_refl tag err _ Call)end.
Qed.
Definition YdA8(r:option(result 64)):=match r with|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma YdA9 {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->Ycai s addr ->evaluate(Ycah,s)=(r,t) ->YdA8 r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[Ycah Ykq prologue Yi guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbSa in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
destruct(clock s=?0)in E;[injection E as<- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_precompile_index,entry))as[out last]eqn:Run in E.
destruct out as[res|];[destruct res|];try solve[injection E as<- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as<- _;exact Logic.I.
- exfalso;eapply YdA7;[exact(proj1 M:code entry=Yh)|exact Run].
Qed.
End Qacj.
Module Qack.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8 QaAG QW1 QUR Qe5 QaAH Qacj QaRL Qaci Qj4.
Definition YdAA(r:option(result 64)):=match r with|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma YdAB {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 104=panSem.Word addr ->Ycai s addr ->evaluate(Ykq,s)=(r,t) ->YdAA r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ destruct(proj2(YdA4 s t msg r Msg Ca E))as[->| ->];exact Logic.I||reflexivity. }
pose proof(Ybe s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(Yayr s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as<- _;exact Logic.I. }
pose proof(YLf s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycak in E;rewrite(evaluate_eqn(Seq a Ycak))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with Ycah in E end.
destruct(evaluate(Ycah,entry))as[o u]eqn:P in E.
pose proof(YdA9 entry u addr o M eq_refl Miss P)as Choice.
destruct o as[res|].
- injection E as<- _;destruct res;exact Logic.I||contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn Ycak)in E;cbn[Ycak Ykq prologue Yi guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;reflexivity||exact Logic.I.
Qed.
Definition YdAC {F}(s:state 64 F)msg:=YiC s msg/\exists addr,Yj s msg 104=panSem.Word addr/\(addr=n2w 0 \/Ycai s addr).
Theorem YdAD {F}(s t:state 64 F)child msg addr ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=panSem.Word msg ->YiC s msg ->Yj s msg 104=panSem.Word addr ->(addr=n2w 0 \/Ycai s addr) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(YdA5 s t ret(proj1 M)Run)as(en&z&before&last&Frame&Ce&Path&Tail&End).
assert(Data:Yy en=Yy s)by exact(f_equal(@Yy F)Frame).
assert(Map:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:Yj en child 112=panSem.Word msg)by(change(Yj(Yl en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:YiC en msg)by(change(YiC(Yl en)msg);rewrite Frame;exact Quiet).
assert(Ca:Yj en msg 104=panSem.Word addr)by(change(Yj(Yl en)msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->Yy z=Yy s/\YdAA r).
{ intros r Good Body;destruct(YdA2 en z child msg r Ce V P Q Good Body)as[(-> &Pure)|(mid&out&Pre&Msg&Pure&Dispatch&Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(YQ _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:Yj mid msg 104=panSem.Word addr)by(unfold Yj;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+destruct(YdA4 mid out msg r Msg Z Dispatch)as(Keep&Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I||reflexivity].
+assert(MissMid:Ycai mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(Ycam mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(YdAB mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v&B&Same&Done)|(err&handler&B&_)].
- destruct(H(Some(panSem.Return v))ltac:(discriminate)B)as(Pure&Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(YdA6 before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _(proj2(H(Some(Exception(strlit "EvmErr")err))ltac:(discriminate)B))).
Qed.
End Qack.
Module Qgx.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Definition YdAE:=map strlit["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)YdAE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YnS {F}(s t:state 64 F)ev rec err rv keys:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)keys=true ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeF ev rec a ->memory t a=memory s a).
Proof.
intros Checked M[empty Empty]Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(Ycg _ _ _ M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(YbI k _(Ybx k 5)YmF(Checked k H)s t _(proj1 M)Run).
- exact(YayC s t ev rec empty err reg spill spent rv(proj1 M)Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k YdAE ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeF ev rec a ->memory t a=memory s a).
Proof. exact(YnS s t ev rec err rv YdAE handler_table_keys). Qed.
Import QaAH QaRL QaJ Qa5B QaRK Qeg QdG.
Lemma YdAF {F}(s entry z:state 64 F)child r:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YjR s child ->Yl entry=Yl s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->Yy z=Yy s.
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
assert(Z:Yj(YC2 entry msg)msg 104=panSem.Word addr)by(change(memory entry(msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(YC2 entry msg))by(change(mapped(Yl entry));rewrite Eq;exact M).
assert(Last:Yy last=Yy(YC2 entry msg)).
{ destruct Miss as[->|[Miss|Flag]].
- exact(Ycag(YC2 entry msg)last msg r eq_refl Z Dispatch).
- apply(Ycat(YC2 entry msg)last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(Ycat(YC2 entry msg)last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold Yj in*;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.
Theorem YdAG {F}(s t:state 64 F)child rec ret keys:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)keys=true ->mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeF child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\
forall a,YeF child rec a ->memory before a=memory s a).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdAF s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(YdAF s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:Ybh st)by(unfold Ybh in*;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YnS st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys&Keep).
destruct(YKU st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
pose proof(f_equal(@Yy F)Res)as Before;change(Yy before=Yy u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R&K&W);destruct(YJV _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_&Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.
Theorem YdAH {F}(s t:state 64 F)child rec ret:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k YdAE ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,YeF child rec a ->memory t a=memory s a).
Proof. exact(YdAG s t child rec ret YdAE handler_table_keys). Qed.
Theorem YdAI {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->YcW s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YcW t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(YdAH s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd4v s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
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
End Qgx.
Module QYU.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz QKN Q9b Qky.
Import QVF QjF QbD Qgx Qiz Qeg Qbm QZ Qb4 QaK QzM Qgp QbG Qa6 QaF.
Theorem YdAJ input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YcW s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yi guestFn_frame_start)en/\Yl en=Yl s/\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Yce s driver head/\Yl head=Yl mid/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
(YjR s child ->YcW head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWD input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaD start_call YuM s t _ eq_refl Run)as(next&Call&Tail).
destruct(Yc5 s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Yce s(Yi guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce s YuM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc5 next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yh(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(YcW(Yl head)bs pl rows n bo arr tx log builder msg fence first);change(Yl head)with(Yl next);rewrite End.
assert(Empty:Ybh en)by(exact(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
exact(YdAI en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End QYU.
Module Qlv.
Import QSV QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK Qacf Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU QaH Qbl Qf5 Qap QnZ Qd2 QbY QbD Qde Qbo Qag QaF.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->YcW t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(Yar k helpers _(YmF,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(YCg s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold Yo;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:YeF ev rec a).
{ change(w2n Yz)with scratchStart in Hi;destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(Yd0j s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End Qlv.
Module Qkz.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw.
Lemma YdAK {F}(s t:state 64 F)ev base sp ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ya9(strlit "ev")8)=Some(ValWord base) ->Ya s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(YbU9,s)=(Some(panSem.Return ret),t) ->forall a,YlI(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=YbUB s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(YLG push_address(Var Local(strlit "v"))s u None _ 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as(G&Write).
destruct(Ybl _ _ _ _ Put)as(Loc&_).
assert(SpU:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Inc&End).
destruct(YbK u z _ _ _ _(YdC u _ ev 16 EvU)
(QU.Ybe u _ sp(n2w 1)SpU)Inc)as(_&_&Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem YYG {F}(s t:state 64 F)ev base capacity sp ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->forall a,YlI(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp(Some(panSem.Return ret)) (YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u capacity(Some(panSem.Return ret)) (YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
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
assert(LoadedValue:eval y(Ya9(strlit "ev")8)=Some(ValWord base)).
{ apply(YeI y ev 8 base Ev);[apply(Ycg s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(YdAK y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qkz.
Module Qhy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ.
Lemma Yqj ev i a:YH ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L&H&_)I Low E;apply(f_equal w2n)in E;rewrite Yq in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yi guestFn_stack_push))Yl2=true.
Proof. vm_compute;reflexivity. Qed.
End Qhy.
Module Qacl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qbk Qat.
Lemma YdAL {F}(root:prog 64)(start s:state 64 F)op:Ya s(strlit "op")op ->forall p depth leaf,YfU op p=Some(depth,Some leaf) ->reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[YfU]in R;try discriminate R.
- destruct(YaEO p1 p2)eqn:Cut;[injection R as _<-;exact At|].
destruct(YfU op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+injection R as _<-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+destruct(YfU op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(YkY _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(YaEM _ _ _ s Arg Test)as Guard;destruct b.
+destruct(YfU op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 1)Guard)].
+destruct(YfU op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 0)Guard)].
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End Qacl.
Module QeF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qe0 Qacl Qam Qbk.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=if boundary f then true else match fuel with O=>false|S n=>match FLOOKUP Yh f with Some(_,(body,_))=>Yeh(effect_function boundary n)body|None=>false end end.
Definition YwC boundary fuel op:=match YfU op dispatcher with|Some(_,Some p)=>Yeh(effect_function boundary fuel)p|_=>false end.
Local Opaque Yh guestAst dispatcher arithmetic_reader arithmetic_read_only YeN evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcF root start P site f args.
Hypothesis M:mapped start.
Lemma Yo1 fuel:forall site f args,effect_function boundary fuel f=true ->YN site f args ->YcF root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP Yh f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(Yux root start P transfer _ IH M b Check _ r t Inside(transfer x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Px)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YdAM fuel op s t r:YwC boundary fuel op=true ->Ya s(strlit "op")op ->reached root start dispatcher s ->P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold YwC in Check;destruct(YfU op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(YdAL root start s op Arg dispatcher j p R At)as Site.
destruct(YkY _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
apply(Yux root start P transfer _(Yo1 fuel)M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End opcode_effects.
End QeF.
Module Qei.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf.
Definition YcH f:=Ydx Y7Y f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "stack_push").
Definition YdAN {F}(s:state 64 F)ev:=exists base sp cap fp top,Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\w2n sp<=w2n cap/\0<w2n cap<=1024/\
scratchStart<=w2n base/\w2n base+32*w2n cap<dimword 64/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top.
Lemma YDe {F}(s:state 64 F)args b ls rt:code s=Yh ->QJ.entry_call s(strlit "stack_push")args b ls rt ->b=Yi guestFn_stack_push/\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs&_&L&_).
assert(D:FLOOKUP Yh(strlit "stack_push")=Some([(strlit "v",Yg7)],(Yi guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool eqn:Accept in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(YHi v(eq_sym Shape))as(a&b&c&d& ->).
intros val V;injection V as<-;reflexivity.
Qed.
End Qei.
Module Qki.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE.
Definition YdAO:=List.map strlit["ev";"cur_cont";"evm_empty"].
Local Opaque dispatcher evaluate Yh.
End Qki.
Module QGE.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC.
Import Parameters.
Import QaF Qhy QRn QPz QpL.
Definition YdAP {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma YdAQ {F}(s t:state 64 F)ev ns sp cap:mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(YbUE,s)=(None,t) ->YdAP s t/\YF t ev/\Yj t ev 8=panSem.Word ns/\locals t=locals s/\Yj t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya3 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Base&Size).
destruct(QgA.copy_call_range s u(Var Local(strlit "ns")) (Ya9(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUG _ _ _ Sp)ltac:(change(dimword 64)with 18446744073709551616;lia)Fit Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAP YbUD eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbK _ _ _ _ _ _(YdC u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybl _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbK _ _ _ _ _ _(YdC v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybl _ _ _ _ Size)as(Lt&Gt).
split;[intros a Small;rewrite Z,B by(apply Yqj;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Yds in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YdAR {F}(s t:state 64 F)ev sp capacity fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->evaluate(YbUI,s)=(None,t) ->YdAP s t/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yj t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUJ _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUG _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyZ bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yqi bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YdAQ x z ev ns sp capacity Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcQ;cbn[locals set_locals];rewrite Loc;apply YbUK|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QGE.
Module QBq.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC.
Import Parameters.
Import QaF Qhy QRn QPz QpL QV5 QGE QJw Qkz QcJ Qdv Qag QbX.
Lemma YdAS {F} (s t:state 64 F)ev sp cap fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->evaluate(YbUQ,s)=(None,t) ->YdAP s t/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*Yzg cap<=w2n top/\Yj t ev 232=panSem.Word(n2w(Yzg cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUQ evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUP YbUI,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUP YbUI,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUR x y size eq_refl Fit Clamp)as Y.
set(n:=Yzg cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yzg;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yzg;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(YdAR y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yzg;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUK|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YdAT {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdAP s t/\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yzg cap)) /\scratchStart<=w2n base/\w2n base+32*Yzg cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUU,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUW y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yiq YbUQ eq_refl y v _ R). }
rename Body into After.
destruct(YdAS y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbUW y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUX mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YQ _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ya9(strlit "ev")8)=Some(ValWord ns))by(apply(YeI mid ev 8 ns Em);[apply(Ycg mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(YdAK mid v ev ns sp ret Em Read Sm ltac:(unfold Yzg in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(Yqj ev 16 a Fr ltac:(lia)ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(Yzg cap):word 64)=Yzg cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yzg;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbUT mid v ev ns sp(n2w(Yzg cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yzg;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem YdAU {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdAP s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(YdAT s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End QBq.
Module QdZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ QdH Qau Qk5 QZ Qah Qgk QV5 QIT QGE QBq QpL QPz QJw QaG QaL Qbl QcY.
Definition Ygu {F}(s:state 64 F)ev:=exists base sp cap fp top,Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\
w2n sp<=w2n cap/\0<w2n cap<=1024/\scratchStart<=w2n base/\w2n base+32*w2n cap<=w2n ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n ev.
Lemma YdAV {F}(s:state 64 F)ev:Ygu s ev ->YdAN s ev.
Proof.
intros(b&h&cap&fp&top&B&H&C&Size&Limit&Floor&Gap&T&Fp&Low&Order&_).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma YdAW {F}(s t:state 64 F)ev:Yy t=Yy s ->Ygu s ev ->Ygu t ev.
Proof.
intros E(b&h&cap&fp&top&Facts);exists b,h,cap,fp,top;unfold Yj in*;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma YdAX {F}(s t:state 64 F)ev base sp cap fp top rv:mapped s ->YH ev ->YF s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Ygu t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(YbUf y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YbUT y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(YbUX y v sp _(proj1 K)ltac:(lia)Body))as(Gl&New&Capacity&Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold Yj in*;rewrite Mem,Globals,Gl.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End QdZ.
Module QRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import asm.
Import panLang.
Import Qak QaL QmY Qyi Qba Qde Qpq QZ QaG QhU Qat QaE Qcg QbZ QcW.
Import lemmas.
Import Qbc QpY QaO QbJ QaC QcS.
Definition YdAY(r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition YdAZ(p:prog 64):=forall F(s:state 64 F),code s=Yh ->eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0)) ->let '(r,t):=evaluate(p,s)in YdAY r/\Yl t=Yl s.
Local Opaque Yh evaluate.
Lemma YdAa:YdAZ(Yi guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[Yi guestFn_stack_pop body evaluate_body].
lazymatch goal with|-context[eval s ?e]=>change(eval s e)with(eval s(Ya9(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I||reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with|-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];split;exact I||reflexivity.
Qed.
Definition YdAb(p:prog 64):=match p with DecCall _ _ f[]_=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma YdAc p:YdAb p=true ->YdAZ p.
Proof.
unfold YdAb;destruct p;try(intro Bad;discriminate Bad).
lazymatch goal with|-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yi guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(YdAa F en C Empty)as Out.
destruct(evaluate(Yi guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _)_=>match FLOOKUP Yh f with Some(_,(b,_))=>YdAb b|_=>false end|_=>false end.
Lemma YdAd p:pop_leaf p=true ->YdAZ p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _*option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve[intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP Yh ?fn]=>destruct(FLOOKUP Yh fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(YdAc b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition YdAe op:=match YfU op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem YdAf {F}(s t:state 64 F)op r:YdAe op=true ->Ya s(strlit "op")op ->code s=Yh ->eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->YdAY r/\Yl t=Yl s.
Proof.
intros Check Arg C Empty Run;unfold YdAe in Check;destruct(YfU op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(YkY _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
pose proof(YdAd p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End QRU.
Module QiX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah.
Definition Y28:=Y7Y++List.map strlit["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)Y28)YdAO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YBf f:YcH f=true ->List.In f Y28.
Proof.
unfold YcH,Y28;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(Ymj _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End QiX.
Module Qka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ QdH Qau Qk5 QZ Qah Qgk QV5 QIT QGE QBq QpL QPz QJw QaG QaL Qbl QcY.
Import lemmas.
Import QdZ Qa5 QRU QbU QkP Qag QiX Qe0.
Lemma YdAg {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->Ygu t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+exact(YdAX s t ev base sp cap fp top rv M Fr Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(proj2(YdAT s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)Top)as(ns&Ptr&Height&Cap&Low' &Span&Lo' &Hi' &Order').
exists ns,(sp+n2w 1)%w,(n2w(Yzg cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold Yzg;change(dimword 64)with 18446744073709551616;lia).
unfold Yzg in*;repeat first[assumption|split|lia].
*destruct(YbUa s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base&sp&cap&fp&top&_&S&C&Size&Limit&_).
destruct(YPr s t ev sp cap ex M Fr Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
exact(YdAW s t ev Eq Live).
Qed.
Lemma YdAh {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->evaluate(Yi guestFn_stack_pop,s)=(r,t) ->Yaf r ->Ygu t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
assert(Read:eval s(Ya9(strlit "ev")16)=Some(ValWord sp))by(apply(YeI s ev 16 sp Ev);[apply(Ycg s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(YdAa F s(proj1 M)Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite<-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(YEH s t ev sp rv Ev Read Run)as(Gl&Height&Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold Yj;rewrite Rest;[exact B|intro E;apply Yds in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold Yj;rewrite Rest;[exact C|intro E;apply Yds in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(YdAW s t ev(YO4 s t tag ex(proj1 M)Run)Live).
Qed.
End Qka.
Module QkX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah QiX QdZ Qa5.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)Y7Y)(List.map strlit["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdAi {F}(s t:state 64 F)f args p ls rt ev r:Ydx Y7Y f=true ->mapped s ->YF s ev ->Ygu s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Ygu t ev.
Proof.
intros Name M Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Enter Run.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Ywq _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y5U ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Yds in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YBO p en ev _ _ _(proj1 M)Ev(Yy0 _ _ Globals) (Ywq _ _ Calls)Check Away)as Safe.
exact(Yg3 p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(Ybx k 5 f((proj1(forallb_forall _ _))Q f(Ymj _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QkX.
Module QyC.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah.
Example prelude_active_pointers:keeps_key(strlit "ev")Ymw Ygi=true/\keeps_key(strlit "cur_cont")Ymw Ygi=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QJ QwH.
Lemma YdAj {F} fn args p(s t:state 64 F)out vs pc ls sh value u:evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Call _ _ _))in Run|- *;cbn[evaluate_body]in Run|- *;rewrite A,L in Run|- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run|- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End QyC.
Module Qnr.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu.
Open Scope N_scope.
 
Definition YdAk(e:exp 64):bool:=match e with|panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true|_=>false end.
Lemma YdAl {F}(s:state 64 F)e v:YdAk e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YdAk];intros S E;try discriminate S;cbn[eval]in E.
- injection E as<-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn[ValWord mem_load mem_load_f]in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as<-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
Qed.
Definition Yju(e:exp 64):option(word 64):=match e with|Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev")then Some k else None|_=>None end.
Lemma YdAm {F}(s:state 64 F)e k ev dst:Yju e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn[Yju]in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as<-.
rewrite(YcLo s _ _ w G)in E;injection E as<-;rewrite n2w_w2n;reflexivity.
Qed.
 
Section Sites.
Context {F:Type}.
 
 
End Sites.
End Qnr.
Module Qacm.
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
Import QN QJ Qaf Qbt.
Open Scope N_scope.
 
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma YdAn sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with|Dec v sh _ b=>(v,sh)::body_decls b|DecCall v sh _ _ b=>(v,sh)::body_decls b|Seq a b|If _ a b=>body_decls a++body_decls b|While _ b=>body_decls b|Call(Some(_,Some(_,(_,h))))_ _=>body_decls h|_=>[]end.
Definition all_decls:list(varname*shape):=List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition YdAo:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition YdAp(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))YdAo).
Definition YdAq(v:varname)(sh:shape):bool:=negb(YdAp v) ||is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with|Dec v sh _ b=>YdAq v sh&&decls_ok b|DecCall v sh _ _ b=>YdAq v sh&&decls_ok b|Seq a b|If _ a b=>decls_ok a&&decls_ok b|While _ b=>decls_ok b|Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h|_=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=decls_ok(fst(snd(snd d))) &&forallb(fun ps=>YdAq(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdAr v sh:YdAq v sh=true ->YdAp v=true ->sh=One.
Proof. unfold YdAq;intros D W;rewrite W in D;cbn in D;exact(YdAn _ D). Qed.
Lemma guest_table_in f d:FLOOKUP Yh f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold Yh at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma YdAs f d:FLOOKUP Yh f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
 
Definition wl_map(m:fmap varname(v 64)):=forall x v,YdAp x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma YdAt:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma YdAu m x v:wl_map m ->(YdAp x=true ->shape_of v=One) ->wl_map(m|+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as<-;exact(S N)|exact(W y w N L)].
Qed.
Lemma YdAv m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m|+ (x,v)).
Proof. intros W L S;apply(YdAu m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma YdAw m x o:wl_map m ->(forall v,o=Some v ->YdAp x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn[res_var].
- exact(YdAu m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w/\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn[MAP ZIP]in I;destruct I as[E|I];[injection E as<- <-;left;cbn in*;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma YdAx {F}(s:state 64 F)f vs b ls rt:code s=Yh ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls/\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
pose proof(YdAs f _ T)as Ok;unfold function_ok in Ok;cbn[fst snd]in Ok.
apply Bool.andb_true_iff in Ok as(Body&Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(YdAr _ _(Params _ In_)N).
Qed.
Local Opaque evaluate Yh.
Lemma YdAy {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yh ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn[decls_ok]in Q;repeat match type of Q with(_&&_)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;try assumption;try(destruct(negb _);assumption);try match goal with H:entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);exact(proj2(YdAx _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact YdAt|
(unfold word_locals;cbn[set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];apply YdAu;[exact W|intros;reflexivity])].
Lemma YdAz {F}(x:prog 64*state 64 F):code(snd x)=Yh ->decls_ok(fst x)=true ->word_locals(snd x) ->forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(YMs _ _ _ _ Step)
(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(YdAy _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact W.
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(D&_).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(YdAu(locals st)x val W);intros N;rewrite<-S;exact(YdAr _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(YdAw(locals u)x _ Du);intros w L N;exact(W x w N L).
-   destruct(eval st e)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YdAv _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as<- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(YdAv _ _ _ _ W L Sh).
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
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAt|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as<- <-;exact W.
- injection E as<- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAt|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(YdAx st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;first[exact D|exact YdAt]].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[exact D|exact YdAt|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&Lw&Sh);exact(YdAv _ _ _ _ W Lw Sh).
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;exact YdAt].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact YdAt].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w&Lw&Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(YdAv _ _ _ _ W Lw Shw)_ _ E).
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(Dk&_).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact YdAt|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(YdAx st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;first[exact D|exact YdAt]].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(YdAu(locals st)x val W);intros N;rewrite S;exact(YdAr _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(YdAw(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
-   destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- injection E as<- <-;exact W.
Qed.
 
Theorem YdB0 {F} root(start:state 64 F)p s:code start=Yh ->decls_ok root=true ->word_locals start ->reached root start p s ->word_locals s/\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws&Qp);pose proof(YP _ _ C _ _ Path)as Cs;split;[|exact(YdAy _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YdAu(locals s)x val Ws);intros N;rewrite<-H0;exact(YdAr _ _ D N).
- exact Ws.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(Q1&_);exact(YdAz(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs&_&L&_);exact(proj1(YdAx s _ vs body ls rt Cs L)).
- destruct H as(vs&_&L&_);exact(proj1(YdAx s _ vs body ls rt Cs L)).
- exact Ws.
- exact(YdAz(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w&Lw&Sh);exact(YdAv _ _ _ _ Ws Lw Sh).
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(YdAu(locals s)key val Ws);intros N;rewrite H1;exact(YdAr _ _ D N).
Qed.
 
Lemma YdB1 {F}(s:state 64 F)x v:word_locals s ->YdAp x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn[eval]in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End Qacm.
Module Qacn.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu Qnr Qacm.
Open Scope N_scope.
Open Scope N_scope.
 
Definition word_value(e:exp 64):bool:=YdAk e||match e with Var Local x=>YdAp x|_=>false end.
Lemma YdB2 {F}(u:state 64 F)e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(YdAl u e v S E)as(w& ->);reflexivity.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate L.
destruct(YdB1 u x v W L E)as(w& ->);reflexivity.
Qed.
Section Sites.
Context {F:Type}.
End Sites.
End Qacn.
Module QoI.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu Qnr Qacm QoZ Qacn.
Open Scope N_scope.
 
Definition YdB3(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition YdB4:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(YdB3(snd d)))QoZ.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x)then(y,N.max m n)::r else(y,m)::add_bound x n r end.
Definition YdB5:list(varname*N):=Eval vm_compute in
List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)QoZ.all_decls[].
Definition YdB6(x:varname):option N:=if existsb(fun n=>bool_decide(n=x))YdB4 then None else
match List.find(fun p=>bool_decide(fst p=x))YdB5 with Some(_,n)=>Some n|None=>None end.
Definition Yn4(x:varname)(sh:shape):bool:=match YdB6 x with|None=>true|Some b=>YdB3 sh&& (size_of_shape sh<=?b)end.
Example guest_sizes_good:forallb(YcLx Yn4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn[LENGTH length];rewrite IH;lia]. Qed.
Lemma YdB7 {F}(s:state 64 F)x b v:Ysd Yn4 s ->YdB6 x=Some b ->eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;pose proof(W x v E)as G;unfold Yn4 in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf&Le);apply N.leb_le in Le.
rewrite<-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if YdAk e then Some 1 else
match e with Var Local x=>YdB6 x|_=>None end.
Lemma YdB8 {F}(u:state 64 F)e n v:Ysd Yn4 u ->value_bound e=Some n ->eval u e=Some v ->N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(YdAk e)eqn:S.
- injection B as<-;destruct(YdAl u e v S E)as(w& ->);cbn;lia.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YdB7 u x n v W B E).
Qed.
Section Sites.
Context {F:Type}.
 
End Sites.
End QoI.
Module QqR.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu Qnr Qacm QoZ Qacn QoI QbD.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma YdB9 {F} root(start:state 64 F)p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->exists v,FLOOKUP(globals s)n=Some v/\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v&Gs&Sv);destruct Step;try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma YdBA(vs:list(v 64))k d:(k<length vs)%nat ->
(length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn[List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn[nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma YdBB {F}(s:state 64 F)x i b v:Ysd Yn4 s ->YdB6 x=Some b ->eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as<-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(YdB7 s x b _ W B);cbn[eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn[flatten]in Whole;pose proof(YdBA vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition YdBC(e:exp 64):option N:=match value_bound e with Some n=>Some n|None=>match e with RField _(Var Local x)=>YdB6 x|Var Global g=>if bool_decide(g=strlit "evm_empty")then Some 1 else None|_=>None end end.
Definition YdBD(dst value:exp 64):bool:=match Yju dst,YdBC value with|Some k,Some n=>w2n k+8*n<=?280|_,_=>false end.
Definition YKN {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v/\shape_of v=One.
Lemma YdBE {F}(u:state 64 F)e n v:Ysd Yn4 u ->YKN u ->YdBC e=Some n ->eval u e=Some v ->N.of_nat(length(flatten v))<=n.
Proof.
unfold YdBC;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as<-;exact(YdB8 u e _ v W Vb E).
- destruct e as[| []x| |i e| | | | | | | | | | | | ];try discriminate B.
+destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as<-.
destruct Em as(w&Gw&Sw);cbn[eval]in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YdBB u x i n v W B E).
Qed.
Section Sites.
Context {F:Type}.
 
End Sites.
End QqR.
Module QyG.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu Qnr Qacm QoZ Qacn QoI QbD QqR Qao.
Open Scope N_scope.
 
Definition residual_stores {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YdBD dst_e val_e=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YcLg rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YcLg rec ev a ->a<>byte_align dst).
 
 
Lemma YRW {F} root(start st:state 64 F)p f args pc ls sh:reached root start p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End QyG.
Module QEa.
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
Import QN QJ QbX Qaf Qbt Qag QAL Qaa QZ QY Qap Qut QlP Qdu Qnr Qacm QoZ Qacn QoI QbD QqR Qao QyG.
Open Scope N_scope.
 
Definition YXQ(p:prog 64):bool:=keeps_key(strlit "ev")neutral p&&keeps_key(strlit "cur_cont")neutral p.
End QEa.
Module Q8a.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import QWv.
Local Opaque evaluate Yh.
 
Theorem YdBF {F}(s t:state 64 F)fp sp val:code s=Yh ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yi guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->exists q,w2n q<=w2n sp/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y2M in First;[|exact C];destruct First as(Test&Next).
destruct(YOy _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yab fp n))by(unfold Yab;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y2M in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YOy _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(YavJ _ _ _ fp(Yab fp n)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&_&G);exists(Yab fp n);split;[exact Cap|].
cbn[globals set_locals];exact G.
Qed.
End Q8a.
Module Qmz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QU Qiy Qay QbI QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YDc(p:prog 64):bool:=match p with|Call _ f args|DecCall _ _ f args _=>Ybq4 f args||bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release")
|_=>false end.
Example neutral_sp_safe:forallb(YaG YDc neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdBG(p:prog 64):bool:=match p with|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(YaG YdBG Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yh.
Hypothesis RootExcl:excludes_site YDc neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:Yqq root.
Lemma YdBH(s:state 64 F)p args:reached root en p s ->YN p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(YaU YDc neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YDc]in Good;apply Bool.orb_false_iff in Good as(G&_);unfold Ybq4 in G;rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;apply Bool.negb_false_iff in G;destruct args as[|x[|y tail]];try discriminate G;destruct x;try discriminate G;match goal with k:varkind|-_=>destruct k end;try discriminate G;unfold YbLW in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma YdBI(s:state 64 F)p args:reached root en p s ->YN p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(YaU YDc neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YDc]in Good;apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma YdBJ(s:state 64 F)p args:reached root en p s ->YN p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(YaU YDc neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YDc]in Good;apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition YdBK:=forall st shape tail,reached root en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->Yd8 cap(globals st).
Hypothesis Prior:YdBK.
Lemma YdBL p s q u:reached root en p s ->YbLM p s q u ->YXT(Yd8 cap)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YP _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yh f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLN in Ex;rewrite D in Ex;pose proof(Yb2K _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybq8 cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YazA in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YIz)by(right;exact K).
exact(Yaz8 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(YdBJ s p args Site Here).
- apply(Ybq8 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yv5 _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Ybq8 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yv5 _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd2 _ _ _ _ _ _ _ _ YzS Look)as(n&_&N& ->).
destruct(YyZ n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(Yqi n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yd2 _ _ _ _ _ _ _ _ Qay.release_lookup Look)as(w& -> &W& ->).
pose proof(YdBH s p args Site Here)as ->.
destruct(YbLn root en s p _ ls sh w Code RootLive Site Here Enter W)as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCt _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YXR=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct Ord as(fp&sp&Fg&Sg&O).
destruct(YdBF(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q&Qle&G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(YdBI s p args Site Here).
Qed.
Lemma YdBM x:reached root en(fst x)(snd x) ->Yqq(fst x) ->YXT(Yd8 cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLC YIz(Yd8 cap)_ lower p s(YP _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Ybq8;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbLP p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YMs _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(YdBL _ _ _ _ Site Writer).
Qed.
Lemma YdBN p s q u:reached root en p s ->Yqq p ->child_run p s q u ->YXT(Yd8 cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbLP p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YdBM(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YdBL _ _ _ _ Site W).
Qed.
Lemma YdBO p s q u:reached root en p s ->Yqq p ->Yd8 cap(globals s) ->child_run p s q u ->lower<=clock u ->Yd8 cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(YdBN _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdBN _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdBN _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdBN _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YdBP(observe:prog 64->bool):forallb(YaG observe Yl4)(functions guestAst)=true ->Yd8 cap(globals en) ->forall p s,reached root en p s ->observe p=true ->lower<=clock s ->Yd8 cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(Yqq p/\(lower<=clock s ->Yd8 cap(globals s))) \/excludes_site observe Yl4 p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Quiet].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(YdBO _ _ _ _ Path Safe(Range ltac:(pose proof(YAr _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yer observe Yl4 Closed _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YDu observe Yl4 Closed _ _ _ _ C H Quiet). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaU _ _ Closed p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
Theorem YdBQ:Yd8 cap(globals en) ->forall p s,reached root en p s ->YdBG p=true ->lower<=clock s ->Yd8 cap(globals s).
Proof. exact(YdBP YdBG cap_observer_excluded). Qed.
End Cap.
Theorem YdBR {F} root(en s:state 64 F)cap p:code en=Yh ->excludes_site YDc neutral root=true ->check_live false root=true ->Yqq root ->Yd8 cap(globals en) ->reached root en p s ->YdBG p=true ->Yd8 cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YdBQ root en C Ex Lv Sf cap(clock s)_ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(YaE _ _ _ _ Visit);lia.
Qed.
Theorem YdBS {F} root(en s:state 64 F)cap p(observe:prog 64->bool):forallb(YaG observe Yl4)(functions guestAst)=true ->code en=Yh ->excludes_site YDc neutral root=true ->check_live false root=true ->Yqq root ->Yd8 cap(globals en) ->reached root en p s ->observe p=true ->Yd8 cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(YdBP root en C Ex Lv Sf cap(clock s)_ observe Closed Init p s Path Mark(N.le_refl _)).
intros st sh tail Visit Earlier.
exact(YdBR root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
 
Theorem YY7 {F} root(en t:state 64 F)cap r:code en=Yh ->excludes_site YDc neutral root=true ->check_live false root=true ->Yqq root ->Yd8 cap(globals en) ->evaluate(root,en)=(r,t) ->Y7z r ->Yd8 cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(YdBM root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(YdBR root en st cap _ C Ex Lv Sf Init Visit
ltac:(cbn[YdBG];apply bool_decide_spec;reflexivity)).
Qed.
End Qmz.
Module QAY.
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
Import QT QN QU QQ QZ QY QA2 Qap QcZ QbD Qut QbX QlP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
|marked_base ev:w2n base+104<=w2n ev ->YH ev ->Yj s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev|marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->YH ev ->Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->kind<>n2w 0 ->Yj s rec 48=panSem.Word m48 ->Yj s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition Ywi {F}(s:state 64 F)base oev ocont rec ev:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
marked_chain s base rec ev/\Yj s base 0=panSem.Word oev/\Yj s base 8=panSem.Word ocont.
Definition YKl(rec ev a:word 64):=YcLg rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma YdBT {F}(s:state 64 F)base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma YdBU {F}(s:state 64 F)base oev ocont rec ev:Ywi s base oev ocont rec ev ->YcLf s base oev ocont rec ev.
Proof. intros(Ev&Cc&Ch&O0&O8);exact(conj Ev(conj Cc(conj(YdBT s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma YdBV {F}(s t:state 64 F)base rec ev:marked_chain s base rec ev ->
(forall a,YKl rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold Yj in*;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->Yj t rec k=Yj s rec k).
{ intros k Kk;unfold Yj;apply Keep;unfold YKl,YcLg;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(YcLh s base prev parent(YdBT s base prev parent Tail))as(Bp&_);lia.
Qed.
Lemma YdBW {F}(s t:state 64 F)base oev ocont rec ev:Ywi s base oev ocont rec ev ->
(forall a,YKl rec ev a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->Ywi t base oev ocont rec ev.
Proof.
intros(Ev&Cc&Chain&O0&O8)Keep Et Ct.
pose proof(YdBT s base rec ev Chain)as Fc.
destruct(YcLh s base rec ev Fc)as(B&R).
assert(Base:forall k,k<=16 ->Yj t base k=Yj s base k).
{ intros k Kk;unfold Yj;apply Keep;left;destruct(YcLi s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(YcLk s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(YdBV s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma YJK {F}(s t:state 64 F)base oev ocont rec ev:memory t=memory s ->globals t=globals s ->Ywi s base oev ocont rec ev ->Ywi t base oev ocont rec ev.
Proof.
intros M G P;apply(YdBW s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
 
Lemma YdBX(rec ev a:word 64):w2n rec+104<=w2n ev ->YKl rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End QAY.
Module QEV.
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
Import QN QJ QbX Qaf Qbt Qag Qax QAL Qaa QZ QY Qap Qut QlP Qdu Qnr QoZ QoI QqR QyG QEa QAY QU QA2.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition mark_store(p:prog 64):bool:=match p with|panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) ||bool_decide(k=n2w 56))
|_=>false end.
Example neutral_no_mark_store:forallb(YaG mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y6l {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YdBD dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YKl rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YKl rec ev a ->a<>byte_align dst).
Lemma YdBY {F}(u:state 64 F)dst_e val_e(rec ev dst:word 64)v(a:word 64):Ysd Yn4 u ->YKN u ->YdBD dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold YdBD;destruct(Yju dst_e)as[k|]eqn:O;[|discriminate];destruct(YdBC val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(YdAm u dst_e k ev dst O Ev D).
pose proof(YdBE u val_e n v W Em Nb V)as Len.
apply(YcLw ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem YdBZ {F} root(start s t:state 64 F)p r base oev ocont rec ev:code start=Yh ->Ypt root=true ->reached root start p s ->YXQ p=true ->decls_good Yn4 p=true ->excludes_site mark_store neutral p=true ->Ysd Yn4 s ->YKN s ->Ywi s base oev ocont rec ev ->Y6l root start ->evaluate(p,s)=(r,t) ->Ywi t base oev ocont rec ev/\(forall a,YKl rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&Kcc).
pose proof(YP _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&Cc&Chain&_);destruct(YcLh s base rec ev(YdBT s base rec ev Chain))as(B&R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(Yal(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|rewrite(proj2(Yal(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,YKl rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(YcLY p s a 0 Cs _(p,s)(reached_root _ _)(Y19 _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu&Cu).
destruct(YdBD e value)eqn:G.
*destruct Em as(w&Gw&Sw).
assert(Es:YKN u).
{ destruct(YdB9 p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdBY u e value rec ev dst v a(proj1(YcM6 Yn4 guest_sizes_good p s _ u Cs Dg Gl Path))Es G Eu R B D V(YdBX rec ev a B Cell)).
*pose proof(YaU mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(Yn _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu&Cu).
exact(Resb e value u dst rec ev(Yn _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(YdBW s t base oev ocont rec ev Placed Keep).
- exact(Yar(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(Yar(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
 
Theorem YdBa {F}(u u1 u2:state 64 F)base oev ocont rec ev parent k:Ywi u base oev ocont rec ev ->Ya u(strlit "rec")rec ->Ya u(strlit "parent")parent ->Yj u rec 0=panSem.Word parent ->Yj u rec 16=panSem.Word k ->k<>n2w 0 ->evaluate(Y3d,u)=(None,u1) ->evaluate(YWx,u1)=(None,u2) ->exists prev m48 m56,Ywi u2 base oev ocont prev parent/\w2n ev+280<=w2n prev/\
Yj u rec 48=panSem.Word m48/\Yj u rec 56=panSem.Word m56/\w2n m56<=w2n m48/\w2n m48<=w2n prev/\scratchStart<=w2n m56/\
memory u2=memory u.
Proof.
intros(Ev&Cc&Chain&O0&O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as<-;contradiction. }
rewrite Saved in P0;injection P0 as<-.
destruct(YcLb _ _ _ _ E1)as(v1&V1& ->);cbn[eval]in V1;unfold Ya in P;rewrite P in V1;injection V1 as<-.
destruct(YcLb _ _ _ _ E2)as(v2&V2& ->).
assert(Ru:Ya(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(YX9 _ _ _ _(Ybe _ _ _(n2w 8)Ru)V2)as(w& -> &Mw).
change(Yj u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as<-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(YdBV u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QEV.
Module Qaco.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qgp QnO.
Import Qgw Qah QbD QQ QJ Qa5w.
Lemma YdBb {F} fn args p(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qaco.
Module Qmv.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qgp QnO.
Import Qgw Qah QbD Qa5w QQ QJ Qaco.
Definition YI1(rec:word 64)(a:word 64):=exists off,off<104/\a=(rec+n2w off)%w.
 
Definition YdBc {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma YdBd {F} root(start:state 64 F)ok:YdBc(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBc R fs_ok)fields(s t:state 64 F)rec ret:R(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yi guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\
Yaww fields s entry rec/\(forall a,~YI1 rec a ->memory entry a=memory s a) /\ evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &L&Call&End).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(YdBb _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _<- _;apply bool_decide_spec;reflexivity));exists[];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YcO _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(YbK s u _(Var Local key)_ w(YdC _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
destruct(IH u(Cl _ _ _ _ Path(seq_right_run _ _ _ _ Put)ltac:(intros;discriminate)ltac:(intros;discriminate)) (YQ _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(entry&last&out&At&Code&Cur&Fields&Upper&Start&End).
+intros i k H;destruct(Keys i k(or_intror H))as(Rb&x&X);split;[exact Rb|exists x;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
*intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
*destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Yds rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem YdBe {F} root(start:state 64 F)fields(s t:state 64 F)rec ret:reached root start(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\
Yaww fields s entry rec/\(forall a,~YI1 rec a ->memory entry a=memory s a) /\ evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof. exact(fill_resume_record_frame_R(reached root start)(YdBd root start fs_ok)fields s t rec ret). Qed.
Theorem YdBf {F} root(start s t:state 64 F)rec ret:reached root start YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall off,Ya s(strlit "out_start")off ->Yj entry rec 72=panSem.Word off) /\
(forall size,Ya s(strlit "out_size")size ->Yj entry rec 80=panSem.Word size) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmI in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YI0,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YI0 ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YI0)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity. }
destruct(YdBe root start YI0 u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qmv.
Module QEb.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qgp QnO.
Import Qgw Qah QbD Qa5w QQ QJ Qaco Qmv.
 
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBc R fs_ok)(s t:state 64 F)rec ret:R YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmI in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YI0,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YI0 ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YI0)u).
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
destruct(fill_resume_record_frame_R R Cl YI0 u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem YdBg {F} root(start s t:state 64 F)rec ret:reached root start YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof. exact(resume_record_marks_R(reached root start)(YdBd root start fs_ok)s t rec ret). Qed.
End QEb.
Module QE8.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax.
Import alignment.
Import Parameters.
 
Definition open_ready {F}(u:state 64 F)msg:=exists fp sp len gas bank,FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp/\(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64/\
Yj u msg 120=panSem.Word len/\w2n len+63<dimword 64/\Yj u msg 40=panSem.Word gas/\Yj u msg 48=panSem.Word bank.
Example start_child_fragments:YXQ Ygi=true/\decls_good Yn4 Ygi=true/\excludes_site YDc neutral Ygi=true/\
check_live false Ygi=true/\
YXQ YmI=true/\decls_good Yn4 YmI=true/\excludes_site YDc neutral YmI=true/\
check_live false YmI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdBh:Yqq Ygi.
Proof. intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdBi:Yqq YmI.
Proof. intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition YdBj(f:funname):bool:=neutral f&&negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qag.entry_ok(strlit "evm_empty")YdBj)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")YdBj Ygi=true.
Proof. vm_compute;reflexivity. Qed.
End QE8.
Module QNi.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz QJ Qay Qjr Qcc Qag Qpj Qpw Qa2 Qah Qgw QQ.
Definition YdBk:=(match Yi guestFn_start_child with Dec _ _ _(Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip)end).
Definition start_setup(p:prog 64):=no_body_return p&&keeps_key(strlit "ev")Ymw p&&keeps_key(strlit "cur_cont")Ymw p&&Ygp(strlit "cm")p&&Ygp(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=YdBk in start_setup a=true/\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YXd {F} (s:state 64 F)parent prev msg kind:=code s=Yh/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\Ya s(strlit "cm")msg/\Ya s(strlit "kind")kind.
Lemma YdBl {F} p q(s t:state 64 F)ret parent prev msg kind:start_setup p=true ->YXd s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(p,s)=(None,u) /\YXd u parent prev msg kind/\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros((((Flow&E) &R) &M) &K) (Cs&Ev&Rec&Msg&Kind)Run.
destruct(Ydv p q s t ret(YbM9 _ Flow)Run)as(u&Pre&Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold YXd,Ya;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(Yar _ _(proj1 active_writer_table)(p,s)Cs E _ _ Pre),(Yar _ _(proj2 active_writer_table)(p,s)Cs R _ _ Pre),
(YlD _ _ M _ _ _ Pre I),(YlD _ _ K _ _ _ Pre I);auto.
Qed.
End QNi.
Module QIJ.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import QWG Qss QIO Qf1 QNi.
Definition YdBm {F} f:=forall vs p ls rt,lookup_code(a:=64)Yh f vs=Some(p,(ls,rt)) ->@YbNO F p.
Local Opaque Yh.
Lemma YdBn {F} allow f d: @YbNP F allow ->FLOOKUP Yh f=Some(YbNM d,(Yi d,One)) ->check_quiet allow(Yi d)=true ->@YdBm F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(YbNQ _ Env _ Check).
Qed.
Local Transparent Yh.
Definition quiet_names names(f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma YdBo {F} names:(forall f,List.In f names ->@YdBm F f) ->@YbNP F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k&In&Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition YdBp:=map strlit["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma YdBq {F}:@YbNP F(quiet_names YdBp).
Proof.
apply YdBo;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(YdBn(fun _=>false)_ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdBn(fun _=>false)_ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdBn(fun _=>false)_ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma YdBr {F}:@YdBm F(strlit "frame_exception").
Proof. apply(YdBn _ _ guestFn_frame_exception YdBq);vm_compute;reflexivity. Qed.
Lemma YdBs {F}:@YdBm F(strlit "frame_start").
Proof.
apply(YdBn(quiet_names[strlit "frame_exception"])_ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply YdBo;intros f[<-|[]];exact YdBr.
Qed.
Lemma YdBt {F}:@YbNO F YmI.
Proof.
apply(YbNQ(quiet_names[strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply YdBo;intros f[<-|[<-|[]]];[exact YdBs|].
intros vs p ls rt L;exact(YdBq(strlit "state_snapshot")_ _ _ _ eq_refl L).
Qed.
End QIJ.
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
Import QN QJ QbX Qaf Qbt Qag Qax QAL Qaa QZ QY Qap Qut QlP Qdu Qnr QoZ QoI QqR QyG QEa QAY QEV QU QA2.
Open Scope N_scope.
Local Opaque evaluate Yh.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition YdBu {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->YdBD dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem YdBv {F} root(start s t:state 64 F)p r base oev ocont rec ev:code start=Yh ->Ypt root=true ->reached root start p s ->YXQ p=true ->decls_good Yn4 p=true ->excludes_site mark_store neutral p=true ->Ysd Yn4 s ->YKN s ->Ywi s base oev ocont rec ev ->YdBu root start ->evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run a La.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&_).
pose proof(YP _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&_&Chain&_);destruct(YcLh s base rec ev(YdBT s base rec ev Chain))as(B&R).
destruct(Yts ev R)as(_&Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in*;lia).
refine(YcLY p s a 0 Cs _(p,s)(reached_root _ _)(Y19 _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite(proj2(Yal(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(YdBD e value)eqn:G.
+destruct Em as(w&Gw&Sw).
assert(Es:YKN u).
{ destruct(YdB9 p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdBY u e value rec ev dst v a(proj1(YcM6 Yn4 guest_sizes_good p s _ u Cs Dg Gl Path))Es G Eu R B D V(or_introl Below)).
+pose proof(YaU mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(Yn _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(Yn _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import QbX Qbt Qpm QJ Qbj QaCv Qa12 QaO QBd QdS.
Theorem YdBw {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YLD addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply Y0s;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y6p.
+apply Y0s;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YcNq YbeD].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YEV _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybl _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma YdBx {F} dst size addr full d p:zero_block d p ->Ya0Y(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@YcNs F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x&Bound&Cur&D)E.
pose proof(Ya0Z(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YAO x size d);split;[apply Ya0X,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(Ya7Q _ _ _(YcNt d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YY9 s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YdBw d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3b p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(Yo2 _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[YuN]in NI;rewrite word_add_n2w in NI.
pose proof(Yo2 _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[YuN]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yo2 _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[YuN]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Theorem YdBy {F}(s:state 64 F)dst size addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->Ye0(Yi guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply YbeE;intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y4j(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y4j in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y5b en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y5b st dst size ->YLD addr cmd st)by exact(Safe en C q t More)end.
apply(YcNx dst size addr).
2:{ apply YcNx;[|apply YcNx;[|intros st _;apply Y0s;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdBx dst size addr true 8)|apply(YdBx dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3Z guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YcNw,YcNv.
all:first[apply(YdBx dst size addr true 32)|apply(YdBx dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y3Z guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qacp.
Module Qq3.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp Qfb QIJ QIO Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv Qax.
Import list.
Import alist.
Open Scope N_scope.
 
Section Family.
Context {F:Type}(W:funname->bool).
 
Definition YdBz(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h|_=>True end.
Definition YdC0(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,W f=true/\YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s) /\YdBz p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start|av_child p s q u:reached_av root start p s ->child_run p s q u ->~YdC0 p s q u ->reached_av root start q u.
Definition YdC1 root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,reached_av root start p s/\W f=true/\YN p f args/\entry_call s f args q ls rt/\e=set_locals ls(dec_clock s).
Lemma Y4V root(start:state 64 F)p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
 
Lemma YdC2 root(start:state 64 F)p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~YN p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f&a&_&_&_&H&_);exact(N f a H). Qed.
Lemma YdC3 root(start:state 64 F)p s q u f a:reached_av root start p s ->child_run p s q u ->YN p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&Wg&H&_).
destruct p;cbn[YN]in Here,H;try contradiction;destruct Here as[->_];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma YdC4 root(start:state 64 F)k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Theorem YdC5 root(start:state 64 F)q u:reached root start q u ->reached_av root start q u \/exists body e,YdC1 root start body e/\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body&e&Call&In)].
+destruct(classic(YdC0 p s q u))as[(f&args&ls&rt&Wf&Here&Entry& -> &_)|Not].
*right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
*left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
 
Definition YdC6(low:word 64->Prop)root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->YdBD dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem YdC7 low root(start:state 64 F):YdC6 low root start ->
(forall body e,YdC1 root start body e ->forall a,low a ->Ye0 body e a) ->YdBu low root start.
Proof.
intros(Av&Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(YdC5 _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(YdC5 _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
 
Definition YdC8 root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->YdBD dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YKl rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YKl rec ev a ->a<>byte_align dst).
Theorem YdC9 root(start:state 64 F):code start=Yh ->(forall f,W f=true ->neutral f=true) ->YdC8 root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->YN p f args ->entry_call s f args q ls rt ->forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->YKl rec ev a ->Ye0 q(set_locals ls(dec_clock s))a) ->Y6l root start.
Proof.
intros C0 Nw(Av&Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(YdC5 _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ Ap))as Cs.
destruct(YcLv s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(YdC5 _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ Ap))as Cs.
destruct(YcLv s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.
 
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma YdCA root(start:state 64 F)p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.
 
Lemma YdCB root(start:state 64 F)p s:YdC8 W root start ->reached_av W root start p s ->YdC8 W p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(YdCA _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(YdCA _ _ _ _ _ _ Rp R)).
Qed.
Lemma YdCC low root(start:state 64 F)p s:YdC6 W low root start ->reached_av W root start p s ->YdC6 W low p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(YdCA _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(YdCA _ _ _ _ _ _ Rp R)).
Qed.
End Transfer.
End Qq3.
Module Qmo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qah QcD Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qacl Qam Qbk QeF Qe0 QdN Qds QfN Qbe Qq3.
 
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader Yh guestAst evaluate.
Section YdCD.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcF root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u.
Lemma YZO(x y:state 64 F):Yy y=Yy x ->Lift x ->Lift y.
Proof. intros E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma YdCE(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma YdCF:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma YdCG n site f args:YEP(effect_function boundary n)f=true ->YN site f args ->YcF root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(YZO x t);[exact(YbV 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply YdCE;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(Yo1 root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma YdCH n p:Yeh(effect_function boundary n)p=true ->Yd0 root start Lift p.
Proof using Type*.
intro Check;refine(Yyp root start Lift YZO _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(YZO x t);[exact(Ydq _(YbV 5)q Pass x t r(YP _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(YdCG n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=Yeh(effect_function boundary n)q=true \/RO q=true.
Lemma YdCI kind f args(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False|_=>True end) ->YdC0(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma YdCJ key sh f args q(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->YdC0(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma YdCK p(s:state 64 F)q u:RO p=true ->child_run p s q u ->~YdC0(eff_B boundary)p s q u ->code s=Yh ->Lift s ->RO q=true/\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in*;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(YZO _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(YZO s u);[exact(Ydq _(YbV 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[]k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro|_=>idtac end);
(apply(YdCI _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(YZO _ _ eq_refl L)]|].
exfalso;apply NE;apply(YdCJ key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(YZO _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(YZO s u);[|exact L].
exact(Ydq _(YbV 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[]k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs&A&Look&_);rewrite C in Look.
apply(YZO s _);[|exact L].
exact(YbV 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YdCL n p(s:state 64 F)q u:Yeh(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~YdC0(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold Yeh in Ck;unfold RO in Ro;destruct Edge;cbn[YeN]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(YZO _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(YdCH n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck|_=>idtac end);apply andb_true_iff in Ck as(_&Wo).
unfold YEP in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCI(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCI(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yh f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZO _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(YZO _ _ eq_refl L)]|].
destruct Ck as(Wo&_);unfold YEP in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCJ key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCJ key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yh f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZO _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(YZO _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfT p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(YdCH n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(YZO _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(YZO u _ eq_refl(YdCG n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem YdCD q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x/\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(YdCF Ps)|exact Ck0].
- destruct IH as(L&n&Ck).
pose proof(Y4V _ _ _ _ _ R)as At;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+destruct(YdCK p s q u Ro Edge NE C L)as(Rq&Lu);split;[exact Lu|exists n;right;exact Rq].
+destruct Ck as[Ck|Ck];[|congruence].
destruct(YdCL n p s q u Ck Ro Edge NE At L)as(Cq&Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y4V _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YdCE;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(YdCD q x Ck0 Ps R))].
Qed.
End YdCD.
End Qmo.
Module PlacedSites.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3.
Local Opaque Yh guestAst evaluate dispatcher arithmetic_reader.
 
Definition placed_at {F}(ev:word 64)(x:state 64 F):=YF x ev/\Ygu x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
End PlacedSites.
End PlacedSites.
Module Qo1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV Qkz QkM QY Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qx9 QW2 QcZ QdH Qau Qk5 QZ QdZ.
Lemma YT0 {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:mapped s ->Ybh s ->YF s parent ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y8 t ->exists child rec,ret=ValWord child/\YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ygu t child/\Yj t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run(hp&fp&top& (Hp&Fp&Top) &_&_&Floor&Order&_).
destruct(YbV3 s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)as(child&rec&base& -> &Ev&Cur&Arena&Below&Bank&_&Ptr&Height&Cap).
destruct Arena as(f' &sp' &Fp' &Sp' &Left&Right).
rewrite Fp in Fp';injection Fp' as<-;rewrite Top in Sp';injection Sp' as<-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32/\0<32<=1024/\scratchStart<=w2n base/\w2n base+32*32<=w2n child/\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End Qo1.
Module QBF.
Import QSV QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK Qacf Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU QaH Qbl Qf5 Qap QnZ Qd2 QbY QbD Qde Qbo Qag QaF QdZ Qa5.
Lemma YWw {F}(s t:state 64 F)ev rec err rv:mapped s ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Ygu s ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Ybh t/\Ygu t ev.
Proof.
intros M Empty Ev Fr Cur Gap(base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Hi&Lo&Low&Ordered&Top)Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(Yar k helpers _(YmF,s)(proj1 M)_ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->Yd0h t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(Yd0j s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Yds in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8(or_introl eq_refl))as(Et&Ct&Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w&Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold Yj;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QBF.
Module Qce.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import QdZ Qgx QBF QaF.
Definition Ya5 {F}(s:state 64 F)ev rec:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygu s ev.
Lemma Yh7 {F}(s t:state 64 F)ev rec:Yy t=Yy s ->Ya5 s ev rec ->Ya5 t ev rec.
Proof.
intros E(V&C&B&P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|exact(YdAW s t ev E P)]]].
Qed.
Theorem YdCM {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->YjR s ev ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ya5 t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&_).
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Ya5 before ev rec).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- exact(Yh7 s before ev rec(eq_trans Eq(YdAF s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))Live).
- destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(YdAF s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
destruct(Yh7 s st ev rec(eq_trans(f_equal(@Yy F)Hst)Same)Live)as(V&R&B&P).
exact(Yh7 u before ev rec(f_equal(@Yy F)Res) (YWw st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(Yh7 last t ev rec End);destruct Pre as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YJV _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qce.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QTB QgH QaA Qa9 QcQ QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QZV QZQ QLU Q2e Qvk Qab4 QKb QXt QUi QabA QabB Qab5 Qaq QabP QabR.
Definition YN9 {F}(s:state 64 F)tab off:word 64:=theWord(Yj s tab off).
Definition YBW {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(YN9 s tab 0))(w2n(YN9 s tab 8)/8)
(Build_table_arrays(YN9 s tab 32)(YN9 s tab 40)(YN9 s tab 48)(w2n(YN9 s tab 80)/2)).
Lemma YqV {F}(s:state 64 F)hp r:Ybd s hp r ->YBW s(Yx r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&pos&next&live&slots&Lay&Head&_).
change(YdI s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
change(Ydh s tab(YrQ slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YBW,YN9;cbn[Yx];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yz)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Ya8 {F}(s:state 64 F)hp stop a b:Ybd s hp a ->Ybd s stop b ->Yx a=Yx b ->a=b.
Proof. intros A B Same;rewrite<-(YqV s hp a A),<-(YqV s stop b B);now rewrite Same. Qed.
End Qb9.
Module Qacq.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl.
Definition YdCN {F}(s:state 64 F)hp msg(other:list table_instance):=exists account storage,List.Forall2(YaR s msg)message_access_rows[account;storage] /\
YCU s account/\YCU s storage/\
exists owns,Yc1 s hp owns(other++[account;storage]) /\
List.NoDup(map Yx(other++[account;storage])).
Lemma YdCO {F}(s:state 64 F)hp msg child other:YdCN s hp msg other ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->exists account storage,Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yaw(YZ storage)account.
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
End Qacq.
Module QhF.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq.
Definition YdCP(child:word 64)(b:word 64)(n:N):=b=child/\n=280.
Definition YeV {F}(s:state 64 F)hp child account storage:=Yx account=Yaa(memory s)child 168/\Yx storage=Yaa(memory s)child 176/\
Yau account=20/\Yau storage=52/\YaP s hp account/\YaP s hp storage/\
Yaw(YZ storage)account/\Yaw(YdCP child)account/\Yaw(YdCP child)storage.
Lemma Y73 {F}(s:state 64 F)floor r child:Ybd s floor r ->w2n floor<=w2n child ->Yaw(YdCP child)r.
Proof.
intros(Base&Width&Wide&Contents)Low b len c n[-> ->]Seg;right.
destruct(Ycw s floor _ _ _ _ Contents Base Wide c n Seg)as(_&_&End);lia.
Qed.
Lemma YdCQ {F}(start:state 64 F):
(forall s child,reached QG.entry_call start(Yi guestFn_rollback_child_access)s ->Ya s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64/\YeV s hp child a b) ->Yd7Z start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp&a&b&Room&Pa&Pb&Wa&Wb&Ra&Rb&Sep&ChildA&ChildB).
exists hp,a,b;exact(conj(proj1(Yd7J a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End QhF.
Module Qoy.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Q3G Qbh QVz Qabb Qabf Qabc.
Theorem Ykr {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcX a in
Ybd s hp r ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YnJ base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd71 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcX;lia).
assert(Rdy:YvL s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yblg s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Len Top Apart Run cell Own).
+refine(Yd7B s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qoy.
Module Qacr.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 Qbh QVz QCw Qabj QZW Qby.
Import Qoy QzI QhF QeQ QjS.
Theorem YdCR {F}(s t:state 64 F)hp child account storage target key value ret:YeV s hp child account storage ->YH child ->Ybd s hp target ->Yaw(YZ account)target ->Yaw(YZ storage)target ->Yo s hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV t hp child account storage.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(Ykr s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(YLl s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,YaP s hp r ->Yaw(YZ r)target ->YaP t hp r).
{ intros r R Sep;apply(Yeq s t hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Contents) &_).
intros b n x Seg Own;destruct(Ycw s hp _ _ _ _ Contents Base Wide b n Seg)as(Low&Len&Top).
exact(W b n x Low Len Top(proj1(Yfk _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply High;destruct Fr as(Low&End&_);change(w2n Yz<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeV;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qacr.
Module QwR.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yi guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yh ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yar k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby.
Lemma YEA {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\YeV s hp child a b.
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
assert(Aeq:a=account)by(exact(Ya8 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor hp b storage(proj1 Rb)Bready Pb)).
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold YeV;rewrite Ac,St;unfold Yaa;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite<-Aeq in Aready;rewrite<-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End QwR.
Module Qnz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybh s/\Ygu s ev/\YcW s bs pl rows n bo arr tx log builder msg fence first.
End Qnz.
Module QId.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Theorem YdCS {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->Live s ->Result s ->
(forall x y j,reached driver s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->Live x ->Result y/\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaL YI driver s)as(k&W).
destruct(YahW s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->reached driver s Yb7 u ->Result u ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros At Before More;[exact Before|].
destruct(YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(YaxJ s));[exact(Rf s(Yc0 s)eq_refl R0)|intros _;exact(Lf s(Yc0 s)eq_refl L0)].
Qed.
End QId.
Module QI0.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qih QB6 QIA QdA Qad Qk5 QlM QI2 QqK QpS QaFW QBX QaFb QaFi QaFh QaAh Qbe.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Lemma YdCT {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->evaluate(YPM,s)=(Some(panSem.Return ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOL).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdCU {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y3l,s)=(Some(panSem.Return ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQZ,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y3l with Seq ?p ?q=>destruct(Ydv p q s t ret(fun a b w R=>Ymq p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVJ s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbV 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydv p q entry z ret(fun a b w R=>Ymq p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVL entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdCV {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->evaluate(YPM,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(Ybta _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOL).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybta _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdCW {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y3l,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQZ,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y3l with Seq ?p ?q=>destruct(Ybtb(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVJ s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(Ybta _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbV 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ybtb(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVL entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QI0.
Module QKl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM.
Example immediate_tail_checked:Yeh(effect_function YcH 2)YQZ=true.
Proof. vm_compute;reflexivity. Qed.
End QKl.
Module Qacs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Definition YdCX key:exp 64:=Op Add[Var Local(strlit "stk");Panop Mul[Op Sub[Op Sub[Var Local(strlit "sp");panLang.Const(n2w 1)];Var Local key];panLang.Const(n2w 32)]].
Definition YdCY(base sp index:word 64):=(base+n2w(32*(w2n sp-1-w2n index)))%w.
Lemma YdCZ {F}(s:state 64 F)key base sp index:Ya s(strlit "stk")base ->Ya s(strlit "sp")sp ->Ya s key index ->w2n index<w2n sp ->eval s(YdCX key)=Some(ValWord(YdCY base sp index)).
Proof.
intros B H I Range;cbn[YdCX eval extra.OPT_MMAP];rewrite B,H,I;cbn.
assert(U:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
assert(V:w2n(sp-n2w 1-index)%w=w2n sp-1-w2n index)by(rewrite word_sub_w2n;[now rewrite U|rewrite word_ls_w2n;apply N.leb_le;lia]).
rewrite(proj1 WORD_ADD_0).
change(Some(ValWord(base+(sp-n2w 1-index)*n2w 32)%w)=Some(ValWord(YdCY base sp index))).
unfold YdCY;replace(32*(w2n sp-1-w2n index))with(w2n(sp-n2w 1-index)%w*32)by lia.
rewrite<-word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Lemma YdCa(base sp index cap ev:word 64):w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n index<w2n sp ->w2n base<=w2n(YdCY base sp index) /\w2n(YdCY base sp index)+32<=w2n ev.
Proof.
intros Fit Size I;unfold YdCY;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qacs.
Module QGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVB n)].
Lemma push_charge_checked n:Yeh(effect_function YcH 1)(push_charge n)=true.
Proof. reflexivity. Qed.
End QGX.
Module Qact.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc Qkx QqJ Qei QGX QaZ QcY Qbl.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya9(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yi guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
End Qact.
Module QQV.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qih QB6 QIA QdA Qad Qk5 QlM QI2 QqK QpS QaFW QBX QaFb QaFc QYr.
Definition YdCb(b:N):exp 64:=Op Sub[Var Local(strlit "op");Const(n2w 143)].
Definition YdCc b:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "op_swap")[YdCb b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=match YfU(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YdCd:=List.map N.of_nat(List.seq 144 16).
Example reflected_swap_routes:List.map routed_leaf YdCd=List.map(fun b=>Some(YdCc b))YdCd.
Proof. vm_compute;reflexivity. Qed.
Lemma YdCe b:144<=b<=159 ->routed_leaf b=Some(YdCc b).
Proof.
intros Range;apply(YbtJ _ _ _ _ reflected_swap_routes).
unfold YdCd;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YdCf {F} (s:state 64 F)b:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->eval s(YdCb b)=Some(ValWord(n2w(b-143))).
Proof.
intros Range O;unfold YdCb;cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 143)%w)=Some(ValWord(n2w(b-143)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 143:word 64)%w)YdCd=List.map(fun i:N=>w2n(n2w(i-143):word 64))YdCd)by(vm_compute;reflexivity).
assert(In:List.In b YdCd)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YbtJ _ _ _ _ Table In).
Qed.
Definition YdCg(n:word 64):=FEMPTY|+ (strlit "item",ValWord n).
Lemma YdCh n:lookup_code Yh(strlit "op_swap")[ValWord n]=Some(Yi guestFn_op_swap,(YdCg n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yh(strlit "op_swap")=Some([(strlit "item",One)],(Yi guestFn_op_swap,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YdCi {F} b(s t:state 64 F)rv:144<=b<=159 ->code s=Yh ->Ya s(strlit "op")(n2w b) ->evaluate(YdCc b,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(Yi guestFn_op_swap,set_locals(YdCg(n2w(b-143)))(dec_clock s))=(Some(panSem.Return v),u) /\Yy t=Yy u.
Proof.
intros Range C O Run;unfold YdCc in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdCf s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdCh in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Lemma YdCj {F} b(s t:state 64 F)rv:144<=b<=159 ->code s=Yh ->Ya s(strlit "op")(n2w b) ->evaluate(YdCc b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->exists u,evaluate(Yi guestFn_op_swap,set_locals(YdCg(n2w(b-143)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yy t=Yy u.
Proof.
intros Range C O Run;unfold YdCc in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdCf s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdCh in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
End QQV.
Module Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz.
Definition YdCk(b:N):= ((95<=?b) && (b<=?127)) ||YwC YcH 3(n2w b).
End Qzq.
Module Qacu.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK QjF Qacf Qiz QgE Qb4 QVF Qap QaF Qcf.
Lemma YdCl {F}(post u:state 64 F)rec:code post=Yh ->globals u=globals post ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=dimword 64 ->caller_path(YkG "frame_start")Yce u prepared post ->forall a,w2n a<scratchStart ->memory u a=memory post a.
Proof.
intros C G Cur Low Fit Path a Small;rewrite G in Cur.
destruct(YfJ _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YUq post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
rewrite<-Mt;apply Keep;intro E;subst a;rewrite Yq in Small by lia;lia.
Qed.
End Qacu.
Module Qb5.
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
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF Qap Qby.
Definition Ybg {F}(s:state 64 F)child msg:=Yaa(memory s)child 168=Yaa(memory s)msg 152/\Yaa(memory s)child 176=Yaa(memory s)msg 160.
Lemma Ynw {F}(s t:state 64 F)child msg:memory t=memory s ->Ybg s child msg ->Ybg t child msg.
Proof. unfold Ybg;now intros ->. Qed.
Lemma YdCm {F}(s t:state 64 F)bs tx msg fence first owns child:YaT s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child ->
(forall addr,YHy owns addr ->memory t addr=memory s addr) ->Ybg s child msg ->Ybg t child msg.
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
End Qb5.
Module QaR.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 QaA Qfh QaI Qc0.
Definition Y7 {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=exists hp old fresh warm,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
Yc1 s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma YAE {F}(s:state 64 F)bs tx msg fence first owns:YaT s bs tx msg fence first owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Group&Unique&Bounds).
exists h,os,fs,ws;exact(conj H(conj A(conj Max(conj Bs(conj Tx(conj Fence(conj Msg(conj Top(conj B(conj T(conj O(conj R(conj W(conj(Y4k s h owns _ Group)(conj Unique Bounds))))))))))))))).
Qed.
Lemma Yqh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet stop:let base:=YS bs pl rows n bo arr tx log builder fence first in
Y7 s bs tx msg fence first(Yah base packet stop) ->Yao s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros base(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W& (Members&Apart) &Unique&Bounds).
exists h,os,fs,ws;split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact Top|]]]]]]]].
split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact W|]]]]].
split;[split;[|exact Apart]|split;[exact Unique|intros b len Own;apply Bounds;now left]].
intros r In;destruct(Members r In)as(Ready&Places);split;[exact Ready|].
intros b len d size Own Reg;exact(Places b len d size(or_introl Own)Reg).
Qed.
End QaR.
Module Qacv.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby QaR.
Theorem YdCn {F}(s t:state 64 F)bs tx msg fence first owns child hp a b o row tab key value ret:Y7 s bs tx msg fence first owns ->Yo s hp ->YeV s hp child a b ->YH child ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV t hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Fr Ac St Other Member Slot M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Sel:exists r,List.In r(old++fresh) /\YaR s(owner_record o bs tx msg)row r).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |contradiction].
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;left;apply in_elt|exact Bind].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;right;apply in_elt|exact Bind]. }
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
assert(Aeq:a=account)by(exact(Ya8 s hp hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya8 s hp hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yx r<>Yx q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yx(old++fresh))[Yx storage](Yx account)Unique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yx(old++fresh)++[Yx account;Yx storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yx(old++fresh))[Yx storage](Yx account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yx(old++fresh))[](Yx storage)TailUnique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir. }
refine(YdCR s t hp child a b r key value ret C Fr(proj1(proj1 Group r R))_ _ Ptr Limit M T K V Run).
- rewrite Aeq;exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
- rewrite Beq;exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
Qed.
End Qacv.
Module Qacw.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yi guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yh ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yar k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby Qacv.
Theorem YdCo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b o row tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeV s hp child a b ->YH child ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV t hp child a b.
Proof.
exact(YdCn s t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child hp a b o row tab key value ret).
Qed.
End Qacw.
Module Qacx.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA Qae QZ QaAl QcQ QQ QaI Qacq QVz QSl QD0 QeQ Qaq Qkt Qbh.
Lemma YdCp {F}(s t:state 64 F)hp msg other:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YdCN s hp msg other ->YdCN t hp msg other.
Proof.
intros Mem Dom Byte(a&b&Rows&A&B&owns&G&ND).
assert(Items:forall q,List.In q(other++[a;b]) ->YCU s q ->YCU t q).
{ intros q I Q;exact(proj2(YhF s t hp q Mem Dom Byte(conj(proj1(proj1 G q I))Q))). }
exists a,b;split.
- inversion Rows as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rb End];subst.
constructor;[|constructor;[|constructor]];unfold YaR,Yan,Yj in*;rewrite Mem,Dom;assumption.
- split;[apply Items;[apply in_or_app;right;cbn;auto|exact A]|split;[apply Items;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[apply(YkI s t hp hp owns _ G(N.le_refl _)Dom Byte);intros;now rewrite Mem|exact ND].
Qed.
Lemma YdCq {F}(s t:state 64 F)hp msg other:Yl t=Yl s ->YdCN s hp msg other ->YdCN t hp msg other.
Proof. intro Fr;exact(YdCp s t hp msg other(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)). Qed.
End Qacx.
Module QC1.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY.
Definition warm_mark_args:list(exp 64):=[Ygp 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qc0 QgH QaA Qdy Qa3 QaW Qb3 Qaq Qacx Qacq QcQ.
End QC1.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ Qbh QVz QCw Qabj QZW Qby QjS QhF.
Lemma YdCr {F}(s:state 64 F)hp r:YaP s hp r ->YaP s Yz r.
Proof.
intros((Base&Width&Wide&Min&Ak&An&Ao&End&Rest) &Link).
pose proof Rest as(pos&next&live&slots&Layout&_);pose proof Layout as((_&_&Hi) &_).
exact(conj(conj Base(conj Width(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj Hi Rest))))))))Link).
Qed.
End Qacy.
Module QtF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 Qaa8 Qaa4 Qaa3 QaaF QlD QaaG QaaI QaaE QaaJ Qme Qb3 QfV Ql6 QCg Q3d.
Definition YdCs tab ord cap(key hp:word 64)size:=w2n key+size+7<=w2n(tab:word 64) \/ (YbYz ord cap key/\ aligned 3 key/\ w2n key+size<=w2n hp).
Lemma YdCt {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->YdCs tab ord cap key hp size ->YzT tab ord cap key size/\YoU tab hp ks ns ord cap stride key size.
Proof.
intros Lay Room Ah[Below|(After&Align&End)];pose proof Lay as((H&N&O) &K&KN&_).
- split;[right;lia|split;[apply Ybkz;lia|split;[lia|apply(Ybl1 s tab ks ns ord pos size stride cap key Lay);[apply Ybkz;lia|lia]]]].
- split;[left;exact After|];unfold YbYz in After.
apply aligned_iff in Align,Ah;change(w2n key mod 8=0)in Align;change(w2n hp mod 8=0)in Ah.
assert(Cells:forall a,Ycz key size a ->w2n key<=w2n a/\w2n a+8<=w2n hp).
{ intros a(j&J& ->);rewrite(YnA key size j ltac:(pose proof(w2n_lt hp);lia)J);lia. }
split;[intros a Read;destruct(Cells a Read);split;[assumption|right;lia]|split;[lia|split;[right;lia|]]].
intros a Read;destruct(Cells a Read);unfold YvI;repeat split;right;lia.
Qed.
End QtF.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme Qbh QtF.
Theorem YdCu {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdCs tab(array_order a)(YcX a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdCt s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(YcX a)key size(Qas.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd6B s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcX a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(Yd6E s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6h frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YtN in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcX in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6o s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5y t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5y t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qacz.
Module Qad0.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF Qp2 QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Q3G QtF Qbh QVz.
Theorem YdCv {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let cap:=YcX a in
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->YzT tab(array_order a)cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,(w2n Yz<=w2n cell \/ (88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp)) ->YnJ base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r) ->YB base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Sep KeyFit M T K V Run base bytes cell Where Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd71 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd6C s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YtN in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcX;lia).
assert(Rdy:YvL s tab(array_keys a)(array_nodes a)(array_order a)size(Qas.table_stride r)cap pos frontier)by(split;[exact Fresh|exists rt,l,g;auto]).
destruct Where as[High|(Base&Len&Top)].
*exact(YcPS s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier(Word value)key ret Rdy(proj1 Nx)ltac:(lia)ltac:(lia)MinCap Heap Floor Limit M T V K Width Run cell High).
*assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(Yblg s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))Base Len Top Apart Run cell Own).
+exact(Yd6w s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row Sep KeyFit M T V K Width Run base bytes cell Apart Own).
Qed.
End Qad0.
Module Qad1.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 Qfh QTa Qs1 QSH Qa3.
Import alignment.
Import Qas QTI QaI Ql5 Qfh QKb QTB QgH QaA Qa9 QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG Qkt QIE QjQ QWT QWU QCD QUi QXl QcQ QeW QXx QXu Qcp Qo0 QD0 QfF QX7 QXm QX4 QfV Qb3 Qme QabV QSl Qaq QfU QYN Qabg Qabh Qp2 QeQ QVz QCw Qabj QZW Qby QjS QhF Qacy QtF Qacz Qad0 Qbh.
Theorem YdCw {F}(s t:state 64 F)hp r peer child key value ret:YaP s hp r ->YaP s hp peer ->Yaw(YZ peer)r ->YH child ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdCs(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->Yaa(memory t)child off=Yaa(memory s)child off) /\
exists stop target,w2n hp<=w2n stop/\Yx target=Yx r/\Yau target=Yau r/\
YaP t stop target/\YaP t stop peer/\Yaw(YZ peer)target/\
Yaw(fun b n=>b=child/\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base&Width0&Wide&Min&Ak&An&Ao&End0&pos0&z&ls&slots0&Lay0&_) &_).
destruct(YdCt s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Relative)as(Sep0&_&KeyRoom&_).
pose proof(YdCv s t hp r key value ret R Ptr Limit Sep0 ltac:(pose proof(w2n_lt hp);lia)M T K V Run)as W.
pose proof P as((PB&PW&PS&PC) &_).
assert(Pt:YaP t hp peer).
{ apply(Yeq s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(Ycw s hp _ _ _ _ PC PB PS b len Seg)as(Low&Len&Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(Yfk _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low&Hi&_);change(w2n Yz<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold Yaa;f_equal;apply(W child 280 _).
+left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(proj1(Yfk _ _)(Y73 s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+unfold YB;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YdCu s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns&ord&stop&H&Align&New)].
+pose proof(Y73 t Yz r child(proj1(YdCr t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_&_&_&Min2&Ak2&An2&Ao2&End&pos&next&live&slots&Layout&_).
pose proof Layout as((_&NR&_) &_&KN&_).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(Y73 t Yz q child(proj1(YdCr t stop q New))(proj1 Fr))as Child.
pose proof(Yd7G s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(YqF t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qad1.
Module Qad2.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF QeQ Qacy Qap Qad1 QtF Q3d.
Theorem YdCx {F}(s t:state 64 F)floor hp child a b key value ret:YeV s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->mapped s ->Ya s(strlit "t")(Yaa(memory s)child 168) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,w2n hp<=w2n stop/\YeV t stop child target b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr KeyLow AlKey Ptr Al Lim Fit M T K V Run.
rewrite<-Pa in T.
assert(Rel:YdCs(Yx a)(array_order(table_arrays_at a))(YcX(table_arrays_at a))key hp(Yau a)).
{ right;split;[pose proof Ra as((_&_&_&_&_&_&_&End&_) &_);unfold YbYz;lia|rewrite Wa;auto]. }
apply(YqF s floor hp a ltac:(lia))in Ra.
apply(YqF s floor hp b ltac:(lia))in Rb.
destruct(YdCw s t hp a b child key value ret Ra Rb Apart Fr Ptr Al Lim Rel M T K V Run)as(Keep&stop&target&Grow&Adr&Width&Updated&Peer&Sep&Child).
exists stop,target;split;[exact Grow|unfold YeV;rewrite(Keep 168 ltac:(lia)),(Keep 176 ltac:(lia)),Adr,Width].
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Updated(conj Peer(conj Sep(conj Child Cb)))))))).
Qed.
End Qad2.
Module Quw.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9.
Local Opaque guestAst.
Import Qab QdL QvC.
Import Qeg Qmi QNF QJ6 QyM Qbl QbY Qn3 QbX Qao QaF QXd Qb4 Qah Q5z Qjx QnZ FrameIterationWork QdG Qe2 Qdj Qac QbG QrE Qga.
Import QUh Q4Q QSW QaQ QbQ QaH Qae Qau QPP QrL QZ.
Import alignment.
Import QTo QTu QFj Qga QC0 Q2d Qfv.
Import lemmas.
Import asm.
Import panLang.
Import Qaad Qkr QbB Qam Qbj Qax Qao QcY QaY Qaw QMr Qof QiH.
Local Opaque guestAst Yh evaluate.
Import QgG QaN QPk Qac QZ8 Qt4 QCe Qbm Qa0 Qad Qae Qpm Qbb QdI Qabx QaH QcQ Qih Qbe Qak Qah.
Import QeW QWJ QaQ QcC QqE Qly QaB QhO QcY QC1 QhF Qad2 Qcp Qby.
Lemma Yiv {F}(s t:state 64 F)hp child a b:Yl t=Yl s ->YeV s hp child a b ->YeV t hp child a b.
Proof.
intros Fr(A&B&Wa&Wb&Ra&Rb&Apart&Ca&Cb);pose proof(f_equal(@memory 64 F)Fr:memory t=memory s)as Mem.
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s t hp a Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Ra)(conj(YhF s t hp b Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem YdCy {F}(s t:state 64 F)child tab key floor hp a b ret:mapped s ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->YeV s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop target,w2n hp<=w2n stop/\YeV t stop child target b.
Proof.
intros M K Ev(D&Slot)Rows Fr Low Ak Hp Ah Lim Fit Run.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;rewrite K in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:Yaa(memory en)child 168=tab)by(change(Yaa(memory s)child 168=tab);unfold Yaa;unfold Yj in Slot;rewrite Slot;reflexivity).
destruct(YdCx en fin floor hp child a b key(n2w 1)rv(Yiv s en _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit M ltac:(rewrite Addr;reflexivity)eq_refl eq_refl SetCall)as(stop&target&Span&Post).
assert(Out:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exists stop,target;exact(conj Span(Yiv fin t _ _ _ _ Out Post)).
Qed.
Theorem YdCz {F}(s t:state 64 F)child tab key floor hp a b:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->YeV s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\exists stop target,w2n hp<=w2n stop/\YeV t stop child target b.
Proof.
intros M K Ev Slot Rows Fr Low Ak Hp Ah Lim Fit Run.
destruct(Yc5 s t None _ _ Run)as(fn&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdCy entry z child tab key floor hp a b ret M eq_refl Ev Slot(Yiv s entry _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit Call)as(stop&target&Span&Post).
split;[exact Names|exists stop,target;exact(conj Span(Yiv z t _ _ _ _ Outer Post))].
Qed.
End Quw.
Module Qgl.
Import QnK QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qb1 Qgr QcK QiS QaA QgH Qbq QsV Qc0 Qaao Qacw Qbh QhF QaI Quw Qby Qap.
Lemma Ycm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yl t=Yl s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E G;pose proof G as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Gl:globals t=globals s)by(exact(f_equal(@globals 64 F)E)).
refine(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp G H _ Al(conj(N.le_refl _)Lim)_ _ _ _ _);try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Lemma YdD0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b row key name:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YH child ->YeV s hp child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->List.In row tx_rows ->Ya s(strlit name)key ->evaluate(YdZ(record_offset row)name,s)=(None,t) ->YeV t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Member Key Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t(record_offset row)name tx(Yx item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YdCo en fin bs pl rows n bo arr tx log builder msg fence first child hp a b transaction_fields row _ key(n2w 1)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yiv s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yiv fin t _ _ _ _ Exit New).
Qed.
Lemma YdD1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b addr ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YH child ->YeV s hp child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YeV t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Addr Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record block_fields bs tx msg)(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YdCo en fin bs pl rows n bo arr tx log builder msg fence first child hp a b block_fields row _ addr(n2w 1)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yiv s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yiv fin t _ _ _ _ Exit New).
Qed.
End Qgl.
Module Qad3.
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
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF QeQ Qby Qbh Qcp Qap QTi.
Theorem YdD2 input ctxt s0 k sys dispatch en last lower bs child hp a b rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch after_block_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yo en hp ->w2n hp<=w2n Yz ->w2n YG<=w2n bs ->w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->YH child ->
(forall f,f=168 \/f=176 ->Yge dispatch(child+n2w f)%w) ->YeV en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YeV last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Order(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Ycx3 input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yx r) ->YaP en hp r ->YaP last hp r).
{ intros r Low R;apply(Yeq en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(Ycw en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YjW en last addr rv(YP _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->Yaa(memory last)child f=Yaa(memory en)child f).
{ intros f Fld;unfold Yaa;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(Ycw en hp _ _ _ _ Rep Base Wide(Yx a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(Yd8y input ctxt s0 k dispatch en last rv nib _ D(Yn _ _ _ _ _ _ Sys Active)Site High(Order _ Fld)Nib);[change(w2n hp<=scratchStart)in Limit;lia|exact Run]. }
unfold YeV;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qad3.
Module Q6X.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yi guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yh ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yar k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QVz QD0 QSl QcQ Qo0 Qcp QZp.
Lemma YdD3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:YaT s bs tx msg fence first owns ->
(forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->Yao s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsF&TxF&Fence&Top&First&Bs&Ts&Block&Tx&Warm& (Items&Apart) &Unique&Bounds)Cover.
apply Ycza;exists hp,old,fresh,warm.
split;[exact H|split;[exact Al|split;[exact Limit|split;[exact BsF|split;[exact TxF|split;[exact Fence|split;[exact Top|split;[exact First|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[split;[|exact Apart]|]]]]]].
- intros r I;destruct(Items r I)as(R&Sep);split;[exact R|intros b len c k O Seg;exact(Sep _ _ _ _(Cover _ _ O)Seg)].
- split;[exact Unique|intros b len O;apply Bounds;now apply Cover].
Qed.
End Q6X.
Module Qad4.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Definition delete_family:=Ydx(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yi guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yh ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yar k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby.
Lemma YdD4 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->Yaw owns a/\Yaw owns b.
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
assert(Aeq:a=account)by(exact(Ya8 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya8 s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;exact(conj(proj2(proj1 Group account Ia))(proj2(proj1 Group storage Ib))).
Qed.
End Qad4.
Module Qrb.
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
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga QTi Qap Qby Qgl Quw Qad3 Q6X Qa6 QgJ Qbb QaI Qaq Qad4 QhF Qcp QeQ Qb5 Qbh Qa3 QwR.
Lemma YdD5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeV s floor child a b ->Ybg s child msg ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->YeV t hp child a b/\Ybg t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdD4 s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&_&_&Fence&Top&First&_).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[104;112;120;168] ->i<=168)by(intros i[<-|[<-|[<-|[<-|[]]]]];lia).
assert(P:forall r,YaP s hp r ->Yaw owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yeq s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YV in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)child i=Yaa(memory s)child i)by(intros i I;unfold Yaa;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia]. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YeV;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !C,!M by auto;exact L.
Qed.
End Qrb.
Module Qad5.
Import QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK QjF Qacf Qiz QgE Qb4 QVF Qap Qcf QbD Qacu QaA QaB QaF Qrb QaI QhF Qb5 Qgx Qd2 QG QQ Qav Qeg QbG.
Lemma YdD6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Ybg s child msg ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->exists hp,YeV t hp child a b/\Ybg t child msg.
Proof.
intros G R L Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&_&Limit&_).
exists hp;apply(YdD5 s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte);[intros addr Bound _;apply Heap;change(w2n hp<=scratchStart)in Limit;lia|exact Slots].
Qed.
Lemma YdD7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec:Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Ybg s child msg ->memaddrs t=memaddrs s ->be t=be s ->code s=Yh ->globals t=globals s ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->caller_path(YkG "frame_start")Yce t prepared s ->exists hp,YeV t hp child a b/\Ybg t child msg.
Proof.
intros G R L Dom Byte C Gl Cur Fr Low Gap Path.
apply(YdD6 s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
- exact(YdCl s t rec C Gl Cur Low ltac:(pose proof(w2n_lt child);lia)Path).
- intros off O;rewrite Gl in Cur;destruct(YfJ _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YUq s last rec C Cur Snap)as(_&Keep);injection Same as Mt _;unfold Yj;rewrite<-Mt;apply Keep;intro E;apply(f_equal w2n)in E.
pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdD8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec rv:Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Ybg s child msg ->mapped s ->Ybh s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->exists hp,YeV t hp child a b/\Ybg t child msg.
Proof.
intros G R L M Empty Ev Cur Fr Low Gap Q Run.
destruct(YdAH s t child rec rv M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YdD6 s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qad5.
Module QFY.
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
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga QTi QwR Qap Qby Qgl Quw Qad3 Q6X Qa6 QgJ Qbb QaI Qaq Qad4 QhF Qcp QeQ Qb5.
Lemma child_rows_data {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YeV s hp child a b ->YeV t hp child a b.
Proof.
intros Mem Dom Byte(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);unfold YeV;rewrite Mem.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(YhF s t hp a Mem Dom Byte Ra)(conj(YhF s t hp b Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Lemma YdD9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:let buf:=YE bs in Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s hp child a b ->Ybg s child msg ->YH child ->Yak bs tx ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->YeV t hp child a b/\Ybg t child msg.
Proof.
intros buf G R L Fr(Lo&Hi)Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdD4 s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(O:owns buf 64)by(left;apply active_key_region).
assert(P:forall r,YaP s hp r ->Yaw owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yeq s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep buf 64 base len O Seg);unfold YV in Sep;lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
change(w2n buf+64<=w2n tx)in Hi.
assert(KeepC:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Around;right;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Around;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeV;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
End QFY.
Module QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ Qhy Qab Qa5 Qad5 QhF Qb5 Qah QFY QwR Qaq QaI Qbh Qrb.
Definition Ydc {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:=Yao s bs pl rows n bo arr tx log builder msg fence first/\
(exists hp,YeV s hp child a b) /\Ybg s child msg.
Lemma YyR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Ydc s bs pl rows n bo arr tx log builder msg fence first child a b ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->Ydc t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) &L)Keys Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&Al&Limit&_).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr)by(intros;apply Heap;change(w2n hp<=scratchStart)in Limit;lia).
split;[apply(YVH s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Limit));try assumption;apply Keys;cbn;auto|].
destruct(YdD5 s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte(fun addr Bound _=>W addr Bound)Slots)as(Rt&Lt);split;[exists hp;exact Rt|exact Lt].
Qed.
Lemma Yol {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ydc s bs pl rows n bo arr tx log builder msg fence first child a b ->Ydc t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros E D B L;apply(YyR s t bs pl rows n bo arr tx log builder msg fence first child a b L);try assumption.
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal fst E:memory t=memory s).
Qed.
End QdE.
Module QQR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ Qhy Qab Qa5 Qad5 QaI QhF Qb5 QdE.
Lemma YdDA {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first a b:Ydx Y7Y f=true ->mapped s ->YF s ev ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Ywq _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y5U ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YBO p en ev _ _ addr(proj1 M)Ev(Yy0 _ _ Globals) (Ywq _ _ Calls)Check Away)as Safe.
exact(Yg3 p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(YAn k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yar _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Yqj;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intros i I E;apply Yds in E;[destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|change(dimword 64)with 18446744073709551616;lia|destruct I as[<-|[<-|[<-|[<-|[]]]]];reflexivity].
Qed.
Lemma YdDB {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YF s ev ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Yi guestFn_stack_pop,s)=(r,t) ->Yaf r ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCC s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YEH s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YO4 s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YCC s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read);now rewrite(proj1(YEH s t ev sp rv Ev Read Run)).
+now rewrite(f_equal snd(YO4 s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Yqj;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intro E;destruct O as[->| ->];apply Yds in E;[discriminate|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Qed.
End QQR.
Module Qad6.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC.
Import Parameters.
Import QaF Qhy QRn QPz QpL.
Definition YdDC(ev addr:word 64):=forall i,List.In i[8;16;232] ->addr<>(ev+n2w i)%w.
Definition YdDD {F}(s t:state 64 F)(ev top:word 64):=forall addr,w2n top<=w2n addr ->YdDC ev addr ->memory t addr=memory s addr.
Lemma YdDE {F}(s t:state 64 F)ev ns sp cap top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=w2n top ->evaluate(YbUE,s)=(None,t) ->YdDD s t ev top/\YF t ev/\Yj t ev 8=panSem.Word ns/\locals t=locals s/\Yj t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya3 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Base&Size).
destruct(QgA.copy_call_range s u(Var Local(strlit "ns")) (Ya9(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUG _ _ _ Sp)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt top);lia)Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAP YbUD eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbK _ _ _ _ _ _(YdC u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybl _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbK _ _ _ _ _ _(YdC v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybl _ _ _ _ Size)as(Lt&Gt).
split;[intros a Bound Away;rewrite Z,B by(apply Away;cbn;auto);apply Around;right;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Yds in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YdDF {F}(s t:state 64 F)ev sp capacity fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->evaluate(YbUI,s)=(None,t) ->YdDD s t ev top/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yj t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUJ _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUG _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyZ bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yqi bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YdDE x z ev ns sp capacity top Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcQ;cbn[locals set_locals];rewrite Loc;apply YbUK|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Bound Away;change(memory z a=memory s a);rewrite(Copy a Bound Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qad6.
Module Qqe.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC.
Import Parameters.
Import QaF Qhy QRn QPz QpL QV5 QGE QJw Qkz QcJ Qdv Qag QbX Qad6.
Lemma YdDG {F} (s t:state 64 F)ev sp cap fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->evaluate(YbUQ,s)=(None,t) ->YdDD s t ev top/\YF t ev/\locals t=locals s/\exists base,Yj t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*Yzg cap<=w2n top/\Yj t ev 232=panSem.Word(n2w(Yzg cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUQ evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUP YbUI,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUP YbUI,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUR x y size eq_refl Fit Clamp)as Y.
set(n:=Yzg cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yzg;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yzg;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(YdDF y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yzg;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a BoundA Away;change(memory u a=memory s a);rewrite(Keep a BoundA Away);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUK|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YdDH {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdDD s t ev top/\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yzg cap)) /\scratchStart<=w2n base/\w2n base+32*Yzg cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUU,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUW y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yiq YbUQ eq_refl y v _ R). }
rename Body into After.
destruct(YdDG y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbUW y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUX mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YQ _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ya9(strlit "ev")8)=Some(ValWord ns))by(apply(YeI mid ev 8 ns Em);[apply(Ycg mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a BoundA Away;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(YdAK mid v ev ns sp ret Em Read Sm ltac:(unfold Yzg in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a BoundA Away)|right;unfold Yzg in Span;lia|apply Away;cbn;auto].
- intro Top;assert(Sz:w2n(n2w(Yzg cap):word 64)=Yzg cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yzg;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbUT mid v ev ns sp(n2w(Yzg cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yzg;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
End Qqe.
Module QSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qlv Qe5 QbD Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH QY QZ QBq QGE Qhy Qgk Qad6 Qqe QdE QdZ Qap Qa5.
Lemma YdDI {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,i=168 \/i=176 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=168 \/i=176 ->YdDC ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply Yds in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yv5 k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all:destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yqj;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(YdAU s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDH s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QSA.
Module QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce.
Definition Yg5 {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:=Ya5 s ev rec/\Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma Yik {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yl t=Yl s ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Frame(Stack&G).
assert(E:Yy t=Yy s)by(change(Yy(Yl t)=Yy(Yl s));now rewrite Frame).
split;[exact(Yh7 s t ev rec E Stack)|apply(Yol s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E);[exact(f_equal(@memaddrs _ _)Frame)|exact(f_equal(@be _ _)Frame)|exact G]].
Qed.
Lemma YdDJ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros E D B(Stack&G);split;[exact(Yh7 s t ev rec E Stack)|exact(Yol s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G)].
Qed.
Lemma Ysr {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(stmt,s)=(r,t) ->YaX r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yg5 x ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdDJ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yux stmt s P Transport _(Yo1 stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAi x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdDA x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdDB(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Yol x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdDI(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Yol x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
End QdV.
Module Qad7.
Import QSV QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK Qacf Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU QaH Qbl Qf5 Qap QnZ Qd2 QbY QbD Qde Qbo Qag QaF Qad5 QaI QhF Qb5 QdE Qdv.
Lemma YdDK {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,YeF ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Yd0j s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k helpers _(YmF,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qad7.
Module Q9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce.
Theorem YdDL {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first a b:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->Yg5 z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(YA,s)=(None,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Yik z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yik z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(Yik u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdDK entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YdDM {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first a b:YwC YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YA,s)=(None,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YdDL s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold YwC in Check;destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YkY _ _ _ Path(YaZ s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ysr leaf(YaZ s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr(Yik s(YaZ s op)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End Q9c.
Module Qad8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs.
Lemma YdDN {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first account storage:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YLG a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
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
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc QcY Qbl Qad8 QdV.
Lemma YdDO {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yi guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya9(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycg s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ya9(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ya9(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya9(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCX(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCZ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCY base sp i);set(pb:=YdCY base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCX(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCZ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRk _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRk _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCa base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCa base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdDN s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (Yik s s6 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)WriteA)as Lu.
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdDN u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(Yik z);[reflexivity|exact Lz]|discriminate End].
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
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qacs Q9V QaY Qbc Qkx QqJ Qei QGX QaZ QcY Qbl.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya9(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yi guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import QdV Qad9.
Lemma YdDP {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(swap_call,s)=(r,t) ->YaX r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yik u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdDO en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(Yik s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdDQ {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "item")item ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yi guestFn_op_swap,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysr _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ysr _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhL _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya9(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycg x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya9(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Yik x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdDP x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdDP x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ysr swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End QadA.
Module QadB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5.
Theorem YdDR {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YPM,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCT s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCV s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCU x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCW x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Yg5 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YIn s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yo;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdD5 s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(Ysr YQZ u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdDJ z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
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
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVB n)].
Import QdV QadB QGX.
Lemma YdDS {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yi guestFn_op_push,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YbVC s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPM,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ysr(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ysr(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhL s u _ _ E);exact Arg).
exact(YdDR u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage(YQ _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem YdDT {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YbtK b Range)as L.
unfold routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yi guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtN b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtg b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdDS en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A Size(Yik s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdDJ u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QadC.
Module Qtm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Definition YdDU b:= ((144<=?b) && (b<=?159)) ||YdCk b.
End Qtm.
Module QadD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qpx QU QbB.
Open Scope N_scope.
Import QaAB.
Definition YdDV(G:YbQz)(e:exp 64):bool:=match e with|RField 0(Var Local k)=>match FLOOKUP G k with Some(Comb(One::_))=>true|_=>false end|_=>YbR2 G e end.
Lemma YdDW {F} G e(s:state 64 F)v:YbR0 G s ->YdDV G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YdDV;destruct e;try solve[intros;eapply YbR3;eassumption].
destruct n;[|intros;eapply YbR3;eassumption].
destruct e;try solve[intros;eapply YbR3;eassumption].
destruct v0;[|intros;eapply YbR3;eassumption].
destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh as[|xs|];try discriminate;destruct xs as[|a xs];try discriminate;destruct a;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YI7 in Env;destruct(FLOOKUP(locals s)m)as[val|]eqn:Read;[|discriminate];injection Env as S.
destruct val as[w|vs|nm fs];try discriminate;destruct vs as[|w vs];try discriminate.
cbn[shape_of list.MAP]in S;injection S as Sw _.
cbn[eval]in E;rewrite Read in E;replace(0<?list.LENGTH(w::vs))with true in E by(symmetry;apply N.ltb_lt;unfold list.LENGTH;cbn;lia);change(Some w=Some v)in E;injection E as ->;exact(Yfh _ Sw).
Qed.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint projection_store_scope(known:YbQz)(p:prog 64):bool:=match p with|Seq a b=>shape_checked a&&projection_store_scope known a&&projection_store_scope known b|If _ a b=>projection_store_scope known a&&projection_store_scope known b|Dec k sh _ b=>projection_store_scope(known|+ (k,sh))b|DecCall k sh f _ b=>allow f&&projection_store_scope(known|+ (k,sh))b|Store a e=>negb(mark p) ||YdDV known e|_=>excludes_site mark allow p end.
Local Opaque evaluate Yh.
Theorem YdDX {F} p:forall known,projection_store_scope known p=true ->forall(s t:state 64 F)a e,code s=Yh ->YbR0 known s ->reached p s(Store a e)t ->mark(Store a e)=true ->forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Q At);congruence];destruct(Ya2 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;cbn[projection_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Yfi;eassumption|apply(YbR1 _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YdDW _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply Yfi;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _(Yfi _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply Yfi;eassumption|eapply YbR1;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End QadD.
Module QadE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs.
Lemma YdDY {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first account storage:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLG a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YyR s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite !Off by lia;lia.
Qed.
End QadE.
Module QYO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qe0.
Local Opaque arithmetic_reader arithmetic_read_only YeN Yh guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaves:forall q,leaf q=true ->Yd0 root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcF root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YdDZ p:YeN leaf allow p=true ->Yd0 root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yd0 root start Lift p).
{ refine(Yyp root start Lift Same _ _ _ _ p Check).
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
End QYO.
Module QadF.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(a b:table_instance).
Let P:=fun x:state 64 F=>Yg5 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma YdDa:mapped start ->YH ev ->forall site f args,YcH f=true ->YN site f args ->YcF root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAi x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdDA x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdDB(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Yol x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YDe x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdDI(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Yol x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YdDb(leaf:prog 64->bool)fuel:mapped start ->YH ev ->
(forall p,leaf p=true ->Yd0 root start P p) ->forall p,YeN(fun q=>leaf q||Yeh(effect_function YcH fuel)q)
(YEP(effect_function YcH fuel))p=true ->Yd0 root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdDJ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YdDZ root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Ysr q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbV 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(Yo1 root start P T YcH(YdDa M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End QadF.
Module Q51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QadD QadE QadF QdN QVq Qbw Qax QaAB QbU.
Definition jump_body(conditional:bool):prog 64:=Yi(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydx(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaG jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeN(fun q=>jump_dest_write q||Yeh(effect_function YcH 2)q)(YEP(effect_function YcH 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfs(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Theorem YdDc {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow.
refine(YdDb _ s ev rec bs pl rows n bo arr tx log builder msg fence first a b jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YdDY x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first a b Fr(YdC x _ ev 0 Ev)_ Live E).
exact(YdDX jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Q51.
Module Qwt.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qih QB6 QIA QdA Qad Qk5 QlM QI2 QqK QpS QaFW QBX QaFb QaFi QaFh QaAh Qbe.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Definition YdDd:prog 64:=match Yi guestFn_op_calldataload with DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition YdDe:prog 64:=match YdDd with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition YdDf:prog 64:=match YdDe with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YdDg {F} (s t:state 64 F)hp ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(YdDd,s)=(Some(panSem.Return ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDe,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOL).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdDh {F} (s t:state 64 F)dst mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->w2n dst+32<dimword 64 ->evaluate(YdDe,s)=(Some(panSem.Return ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)32/\
evaluate(YdDf,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdDe with Seq ?p ?q=>destruct(Ydv p q s t ret(fun a b w R=>Ymq p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVJ s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbV 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydv p q entry z ret(fun a b w R=>Ymq p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVL entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdDi {F} (s t:state 64 F)hp ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(YdDd,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDe,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap E;destruct(Ybta _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOL).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybta _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdDj {F} (s t:state 64 F)dst mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->w2n dst+32<dimword 64 ->evaluate(YdDe,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)32/\
evaluate(YdDf,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yy t=Yy z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdDe with Seq ?p ?q=>destruct(Ybtb(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVJ s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
assert(Code:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(Ybta _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbV 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ybtb(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVL entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qwt.
Module QadG.
Import Base Classical.
Import panLang.
Import QdN.
Section Nodes.
Variable leaf:prog 64->bool.
Variable callee:funname->bool.
Lemma YdDk p:leaf p=true ->YeN leaf callee p=true.
Proof. intros H;destruct p;cbn[YeN];now rewrite H. Qed.
Lemma YdDl k sh f args q:callee f=true ->YeN leaf callee q=true ->YeN leaf callee(DecCall k sh f args q)=true.
Proof. intros F Q;cbn[YeN];destruct(leaf _);[reflexivity|now rewrite F,Q]. Qed.
Lemma YdDm p q:YeN leaf callee p=true ->YeN leaf callee q=true ->YeN leaf callee(Seq p q)=true.
Proof. intros P Q;cbn[YeN];destruct(leaf _);[reflexivity|now rewrite P,Q]. Qed.
Lemma YdDn k sh e q:YeN leaf callee q=true ->YeN leaf callee(Dec k sh e q)=true.
Proof. intros Q;cbn[YeN];now destruct(leaf _). Qed.
End Nodes.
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
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5 Qwt.
Example calldata_end_checked:Yeh(effect_function YcH 2)YdDf=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdDo {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YdDd,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDe,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDg s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDi s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDf,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDh x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDj x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Yg5 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YIn s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yo;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdD5 s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(Ysr YdDf u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdDJ z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QadH.
Module QadI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM.
Import QdV QdE Qbh Qrb QaI QhF Qb5 Qwt Qa0 QadG QadF QadH QRn QdN Ql8.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdDd)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yeh(effect_function YcH 2)p.
Local Definition data_call:=YEP(effect_function YcH 2).
Lemma calldata_load_checked:YeN data_leaf data_call(Yi guestFn_op_calldataload)=true.
Proof.
cbn[Yi guestFn_op_calldataload body];apply YdDl;[vm_compute;reflexivity|apply YdDm].
- apply YdDk;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdDn,YdDl;[vm_compute;reflexivity|].
change(YeN data_leaf data_call YdDd=true);apply YdDk;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdDd,s)<>(None,t).
Proof.
intro E;unfold YdDd in E;cbn[Yi guestFn_op_calldataload body]in E.
destruct(YbUJ _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUJ _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya3 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUJ _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yaox p eq_refl u z3 E4)end.
Qed.
Theorem YdDp {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yi guestFn_op_calldataload,s)=(r,t) ->YaX r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow;set(prog:=Yi guestFn_op_calldataload)in*.
refine(YdDb prog s ev rec bs pl rows n bo arr tx log builder msg fence first a b chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YdDo x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first a b(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End QadI.
Module QadJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh.
Lemma YdDq {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
(exists cost,YfU op dispatcher=Some(cost,Some(Ykj f))) ->lookup_code Yh f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->Yg5 z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(YkY _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykj in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Yik u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Yik u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QadJ.
Module QHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq QdV Q9c QadA QadC Qtm.
Theorem YdDr {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCe b Range)as L.
unfold QQV.routed_leaf in L;destruct(YfU _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkY _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCg(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCg;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yi guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCi b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCj b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdDQ en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A(Yik s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdDJ u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YQ _ _ _ _ Run M)),(proj2(YQ _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem YdDs {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first account storage:YdDU b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(YA,s)=(None,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold YdDU,YdCk in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A&B);apply N.leb_le in A,B.
apply(YdDL s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdDr b(YaZ s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yik s(YaZ s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(YdDM s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
apply(YdDL s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdDT b(YaZ s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yik s(YaZ s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
Qed.
End QHQ.
Module QadK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QdE Qad7 QdV Qce Qgd Q9c Qsk QEh Q51 QadI QadJ QHQ Qtm.
Definition YdDt b:=((b=?53) ||(b=?86) ||(b=?87))%bool.
Definition YdDu b:=YdDt b||YdDU b.
Theorem YdDv {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first a st:YdDu b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first a st ->evaluate(YA,s)=(None,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first a st.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(YdDs s t ev rec b bs pl rows n bo arr tx log builder msg fence first a st Old Fetch M Fr Low Gap Live Call)].
apply(YdDL s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaZ s(n2w b))in*.
pose proof(Yik s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
unfold YdDt in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(YdDq en z(n2w 53)(strlit "op_calldataload")(Yi guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDp entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yik en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdDq en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDc false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yik en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdDq en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yh ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yh f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdDc true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yik en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End QadK.
Module QIl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq QdV Q9c QadA QadC Qtm QRU QadK.
Definition YdDw {F}(s:state 64 F)(op:word 8):=YdDu(w2n op)=true \/(YdAe(w2w op)=true/\eval s(Ya9(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem YdDx {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first account storage:YdDw s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg5 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(YA,s)=(None,t) ->Yg5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros[Static|(Pop&Empty)]Fetch M Fr Low Gap Live Call;[exact(YdDv s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)|].
apply(YdDL s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaZ s(w2w op))in*.
pose proof(proj2(YdAf en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(Yik s z ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq Live).
Qed.
End QIl.
Module QadL.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv.
Lemma YdDy {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof.
intros At E;destruct(YbLs _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YdDz {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yh ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous kind msg -> (forall en:state 64 F,reached finish_body s Ycs en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->Ye0 Ycs en(rec+n2w 8)%w) ->evaluate(Yi guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YdDy _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YdDy _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YdDy _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YdDy _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YdDy _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with Ycs in Body';destruct(Ydv Ycs rest entry _ _(YbM9 _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(YlD(strlit "rec")Ycs eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(Yg3 Ycs entry(rec+n2w 8)%w Code(ParentSlot entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (Ycs,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXY _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEC pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6E st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QadL.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD.
Import Qpz QcZ Qbt QbX Qrx QDm Qkf QSk Qjr QCO QadL QaU Qja QbG.
Import FrameIterationWork Qba Qay QY Qde Qac Qak Qcv QaC QbJ Qe5 QdY QN9 QIq QnJ Qje QmY QcW QiD Qeh Qhr QJ QN QG Qpy Qy7 QbZ Qat QaE QT Qaf.
Definition YdE0 {F} root(start z t:state 64 F)exn:=exists h last,reached root start YwS h/\Yl h=Yl z/\FLOOKUP(locals h)(strlit "err2")=Some exn/\
evaluate(YwS,h)=(None,last) /\Yl t=Yl last.
Lemma YdE1 {F} root(start s t:state 64 F):code s=Yh ->reached root start YGS s ->evaluate(YGS,s)=(None,t) ->exists en,reached root start finish_body en/\Yl en=Yl s/\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdE0 root start z t exn)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YGS evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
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
Lemma YdE2 {F} (s t:state 64 F):code s=Yh ->eval s(Ya9(strlit "ev")160)=Some(ValWord(n2w 0)) ->evaluate(QdY.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Clean Run;destruct(YbE _ _ _ _ _ Run I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YaL YI(Yi guestFn_frame_epilogue)st)as(j&W);exact(proj1(YapA st z rv j Clean Body W))end.
Qed.
End QoR.
Module QadM.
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
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Definition YdE3:=match Yj6 with Seq _ q=>q|_=>panLang.Skip end.
Definition YxH:=match YdE3 with Seq _ q=>q|_=>panLang.Skip end.
Definition journal_call:prog 64:=Call(Some(None,None))(strlit "state_restore")[Var Local(strlit "prep_snapshot")].
Example cleanup_order:Yj6=Seq Ybpi YdE3/\YdE3=Seq journal_call YxH.
Proof. split;reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma YdE4 {F}(s t:state 64 F)ret:evaluate(Yj6,s)=(Some(panSem.Return ret),t) ->reached Yj6 s YdE3 s/\evaluate(YdE3,s)=(Some(panSem.Return ret),t).
Proof.
intros Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybpi,s))as[[r|]mid]eqn:Gate.
{ injection Run as -> ->;exfalso;exact(@YMo F(fun _=>false)(fun _=>False)ltac:(intros e Bad;discriminate Bad)Ybpi eq_refl s t ret Gate). }
assert(Mid:mid=s).
{ pose proof Gate as G;change(evaluate(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybph panLang.Skip,s)=(None,mid))in G.
rewrite evaluate_eqn in G;cbn[evaluate_body]in G;destruct(eval s _)as[[[w]| |]|]in G;try discriminate G.
destruct(negb _)in G;[|rewrite(evaluate_eqn panLang.Skip)in G;now injection G].
match type of G with evaluate(?p,?u)=_=>let body:=eval hnf in p in change(evaluate(body,u)=(None,mid))in G end.
do 4(lazymatch type of G with evaluate(Seq ?first ?tail,?st)=_=>rewrite(evaluate_eqn(Seq first tail)st)in G;cbn[evaluate_body]in G;rewrite fix_clock_evaluate in G;destruct(evaluate(first,st))as[[?|]?]in G;[discriminate G|]end).
rewrite(evaluate_eqn(Raise _ _))in G;cbn[evaluate_body]in G.
destruct(FLOOKUP _ _)in G;try discriminate G;destruct(eval _ _)in G;try discriminate G;destruct(_&&_)%bool in G;discriminate G. }
subst mid;split;[rewrite(proj1 cleanup_order);eapply reached_child;[apply reached_root|apply seq_right_run;exact Gate]|exact Run].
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
Import Parameters.
Import QG QT QN QJ Qaf QbC QaEz QaYU QadM Qdj QaK QQ QaM Qai QbE Qam QbB QU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YdE5 {F}(h t:state 64 F)ret:evaluate(Yj6,h)=(Some(panSem.Return ret),t) ->exists err,Ya h(strlit "perr")err.
Proof.
intro Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Ybpi)in Run.
change Ybpi with(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybph panLang.Skip)in Run.
cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals h)(strlit "perr"))as[[[w]| |]|]eqn:P;[exists w;exact P|..].
all:discriminate Run.
Qed.
Theorem YdE6 {F}(start h:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->exists msg bank,Ya h(strlit "msg")msg/\w2n msg+176<=scratchStart/\Ya h(strlit "prep_reservoir")bank.
Proof.
intros M Base Prior Saved At Time;pose proof(proj1 M)as C.
destruct checked_child_restore_parents as(_&_&_&H0&H1&H2&H3&H4&_).
destruct(Yko _ _ _ _ _ H0 C At eq_refl)as(u&P0&E0).
destruct(Yko _ _ _ _ _ H1 C P0 eq_refl)as(v&P1&E1).
destruct(Yko _ _ _ _ _ H2 C P1 eq_refl)as(z&P2&E2).
destruct(Yko _ _ _ _ _ H3 C P2 eq_refl)as(y&P3&E3).
destruct(Yko _ _ _ _ _ H4 C P3 eq_refl)as(x&P4&E4).
pose proof(YAr _ _ _ _ E0);pose proof(YAr _ _ _ _ E1);pose proof(YAr _ _ _ _ E2);pose proof(YAr _ _ _ _ E3);pose proof(YAr _ _ _ _ E4).
destruct(Ycwt start x lower M Base Prior Saved P4 ltac:(lia))as(msg&Msg&Ext).
assert(My:Ya y(strlit "msg")msg)by(inversion E4;subst;exact Msg).
assert(Mz:Ya z(strlit "msg")msg).
{ unfold Y8J in E3;inversion E3;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P3)Fn L)as Bad;discriminate Bad end.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact My. }
assert(V:Ya v(strlit "msg")msg/\exists bank,Ya v(strlit "prep_reservoir")bank).
{ unfold YbA4 in E2;inversion E2;subst.
match goal with H:One=shape_of ?w|- _=>destruct(Yfh w(eq_sym H))as[b ->]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Mz|eexists;reflexivity]. }
destruct V as(Mv&bank&Bank).
assert(U:Ya u(strlit "msg")msg/\Ya u(strlit "prep_reservoir")bank).
{ unfold YbA3 in E1;inversion E1;subst;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
unfold YJs in E0;inversion E0;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);assert(Fn:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P0)Fn L)as Bad;discriminate Bad end.
- exists msg,bank;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct U;auto.
Qed.
End QadN.
Module QadO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Definition YdE7:prog 64:=Call(Some(None,None))(strlit "refill_frame_state_gas")[].
Definition YdE8:prog 64:=Call(Some(None,None))(strlit "frame_halt")[Var Local(strlit "perr")].
Lemma YdE9 {F}(s t:state 64 F)child:mapped s ->YH child ->YF s child ->Yl6 s child ->evaluate(YdE7,s)=(None,t) ->locals t=locals s/\YF t child/\Yl6 t child.
Proof.
intros M Fr Ev Pack Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "refill_frame_state_gas")=Some([],(Yi guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
split;[reflexivity|exact(Yd0e(set_locals ls(dec_clock s))mid child v M Fr Ev Pack Body)].
Qed.
Lemma YdEA {F}(s t:state 64 F)child err:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->Yl6 s child ->evaluate(YdE8,s)=(None,t) ->Yl6 t child.
Proof.
intros M Fr Ev Err Pack Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "frame_halt")=Some([(strlit "err",One)],(Yi guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?en)=_=>eapply(Yd0f en mid child err v)end;[exact M|exact Fr|exact Ev|reflexivity|exact Pack|exact Body].
Qed.
Definition YdEB:=match YxH with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem YdEC {F}(s t:state 64 F)child msg bank err ret:mapped s ->YH child ->YF s child ->Yl6 s child ->Ya s(strlit "msg")msg ->w2n msg+56<=w2n child ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->evaluate(YxH,s)=(Some(panSem.Return ret),t) ->Yl6 t child.
Proof.
intros M Fr Ev Pack Msg Gap Bank Err Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfs(strlit "ev")200)(Const(n2w 0)))(Seq YdE7(Seq YdE8 YdEB))),s)=
(Some(panSem.Return ret),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t ret eq_refl End)as(last&Halt&Restore)end.
pose proof Fr as(_&Fit&_);change(w2n child+280<=2965299200)in Fit.
assert(Pu:Yl6 u child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pack|exact(Ybe s _ msg(n2w 48)Msg)|exact(Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))| |exact First].
intros a[->| ->]Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Py:Yl6 y child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pu|exact(YdC u _ child 200 Eu)|exact(eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))| |exact Second].
intros a H;exact(Yd0d child(n2w 0)(n2w 0)a 200 Fr H ltac:(lia)). }
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YdE9 y z child My Fr Ey Py Refill)as(Lz&Ez&Pz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YdEA z last child err(YQ _ _ _ _ Refill My)Fr Ez Er Pz Halt)as Final.
assert(Keep:forall a,memory t a=memory last a).
{ intros a.
exact(YbkF YdEB last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdEB eq_refl _ _ _(reached_root _ _)Restore Logic.I). }
destruct Final as(sp&fp&X&Y&Bound&Al&Safe);exists sp,fp;unfold Yj in*;rewrite !Keep;auto.
Qed.
End QadO.
Module QadP.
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
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Import Parameters.
Import QG QiY QadM QBZ QkZ QaC Qde Qbr Qg2 Qabv QgE QadN QadO Qaj Qai QbE Qab QAl Qau QjL QQ.
Import lemmas.
Local Opaque evaluate Yh.
Lemma YdED {F}(s t:state 64 F)ret:FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)(strlit "journal_n") ->evaluate(Yd3k,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YFP(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YFP in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in*.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(YapI s w G n)as(snap&size&L&Q&Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite<-Sync,L in Q;injection Q as<-;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YdEE {F}(s t:state 64 F):code s=Yh ->YAf s ->evaluate(journal_call,s)=(None,t) ->Yl t=Yl s/\locals t=locals s.
Proof.
intros C Sync Call;destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "prep_snapshot"))as[val|]eqn:V in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3k,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdED en z rv);[change(Some val=FLOOKUP(globals s)(strlit "journal_n"));unfold YAf in Sync;rewrite<-Sync;exact(eq_sym V)|exact Body])end.
subst z;split;reflexivity.
Qed.
Theorem YdEF {F}(start h t:state 64 F)lower child:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->opened_child_layout h child ->Yl6 h child ->YAf h ->evaluate(Yj6,h)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yl6 t child.
Proof.
intros M Base Prior Saved At Layout Packet Sync Run Time;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdE6 start h lower M Base Prior Saved At ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(msg&bank&Msg&Ext&Bank).
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u C Sync Call)as(Frame&Local).
assert(U:reached Yj6 h YxH u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Call]).
apply(YdEC u t child msg bank err(ValWord child) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At U))(proj1 Layout)).
- change(YF(Yl u)child);rewrite Frame;exact(proj1(proj2 Layout)).
- change(Yl6(Yl u)child);rewrite Frame;exact Packet.
- unfold Ya;rewrite Local;exact Msg.
- destruct Layout as((Floor&_) &_);lia.
- unfold Ya;rewrite Local;exact Bank.
- unfold Ya;rewrite Local;exact Err.
- exact Rest.
Qed.
End QadP.
Module Qwj.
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
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Import Parameters.
Import QG QiY QadM QBZ QkZ QaC Qde Qbr Qg2 Qabv QgE QadN QadO Qaj Qai QbE Qab QAl Qau QjL QQ.
Import lemmas.
Local Opaque evaluate Yh.
Import QadP QoR QdY Qaw QaY Qak.
Lemma YdEG {F}(s t:state 64 F)arg w:code s=Yh ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Call;destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(Yd3k,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdED en z rv);[exact(eq_sym Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma YdEH {F}(s t:state 64 F)w:code s=Yh ->eval s(Ya9(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->evaluate(QdY.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
cbv[Yi guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydv _ _ _ _ _(fun x y v H=>Yiq p eq_refl x y _ H)Body)as(mid&Choose&End)end.
assert(Same:Yl mid=Yl en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YdEG en mid(Ya9(strlit "cur_cont")24)w C A Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;exact Same.
Qed.
End Qwj.
