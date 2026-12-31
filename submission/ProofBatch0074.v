From Candidate Require Import ProofBatch0069 ProofBatch0068 ProofBatch0047 ProofBatch0054 ProofBatch0046 ProofBatch0011 ProofBatch0028 ProofBatch0000 ProofBatch0012 ProofBatch0007 ProofBatch0039 ProofBatch0003 ProofBatch0034 ProofBatch0053 ProofBatch0020 ProofBatch0013 ProofBatch0001 ProofBatch0024 ProofBatch0002 ProofBatch0061 ProofBatch0073 ProofBatch0014 ProofBatch0045 ProofBatch0006 ProofBatch0032 ProofBatch0065 ProofBatch0040 ProofBatch0037 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0036 ProofBatch0044 ProofBatch0052 ProofBatch0018 ProofBatch0070 ProofBatch0022 ProofBatch0035 ProofBatch0055 ProofBatch0056 ProofBatch0049 ProofBatch0025 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0051 ProofBatch0041 ProofBatch0057 ProofBatch0005 ProofBatch0062 ProofBatch0026 ProofBatch0058 ProofBatch0010 ProofBatch0009 ProofBatch0004 ProofBatch0063 ProofBatch0064 ProofBatch0067 ProofBatch0071 ProofBatch0059 ProofBatch0019 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QUI.
Import Qog QhQ Qdr Qeo QeJ Qay QqC QaP.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QqP Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QSx Qfs QEx QcD.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition YeXu {F}(s:state 64 F)(cell:word 64):=exists bo arr idx pl rows n bs,YFl s bo arr idx/\withdrawal_inputs s pl rows n bs/\ YIr s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcV s hp directory parts records zones/\ Y4U s hp bs parts records zones/\ YwS directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YD bs)+64<=w2n arr+128/\ YcI parts records zones bs 80/\ YcI parts records zones cell 8/\ YcI parts records zones keybuf 64/\ YcI parts records zones(YD bs)52.
End QUI.
Module Qvt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcb QUI QqP Qma QbX Qae QU QQ QN QT QJ QeS Qev.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YeXv {F}(s:state 64 F)bo arr pl rows n bs cell:Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeXu s cell.
Proof.
intros P(Inputs& (idx&Journal) &Block&Resources).
exists bo,arr,idx,pl,rows,n,bs;exact(conj Journal(conj(conj P Inputs)(conj Block Resources))).
Qed.
Lemma YeXw {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YHF,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M Run Catalog;pose proof Catalog as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
change YHF with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
apply(Ye9w s(set_global(strlit "bal_index")v s)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;cbn[set_global set_globals globals];now rewrite FLOOKUP_UPDATE) (conj(N.le_refl _)(proj2 Range))eq_refl eq_refl).
- intros a _ _;reflexivity.
- assert(No:~List.In(strlit "bal_index")Yha)by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
- exact Catalog.
Qed.
End Qvt.
Module QCW.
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
Import Qcb QqC QUI Qvt QqP Qma QbX Qae QU QQ QN QT QJ QeS Qev Qti Qdr Qab Qaz Qdz QeO QdT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeXx {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(Yrv,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M Run C.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YXK en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(Ye9v s(set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End QCW.
Module QS5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QOX Qai Qa8 Qbx QG.
Import QOw Qcj QDM Qmr Qas QuJ ProtectedGlobal Qc4 Qsq Qac.
Import QoJ QaZS Qik Qaa QZ.
Theorem YeXy {F}(start s t:state 64 F)lower v bo arr idx:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ym3 s ->evaluate(Ym3,s)=(Some(panSem.Return v),t) ->YJ1 s bo arr idx ->YJ1 t bo arr idx.
Proof.
intros M B U P Cut At Run(hp&buf&bs&tab&H&Sk&Low&OutGap&Fields&Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ refine(Yld YcpG start s Ym3 lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base&fp&sp&Ptr&Order).
destruct Ptr as(Heap&Fp&Sp);unfold Yn in H;rewrite H in Heap;injection Heap as<-.
assert(Ptr:YaH s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_&Slot&Floor&Gap&Fit&Sep&Shape).
destruct(Ycpo s t hp fp sp v bs Ms Ptr Order ltac:(lia)Run)as(fin&New&Ordered&Grow&_).
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(Yap _ _ Stable(_,s)(proj1 Ms)(eq_refl:keeps_key sk_key Ydu Ym3=true)_ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Ext&Hi) &V);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")Ycvc Ym3=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+intros j w Member;destruct(V _ _ Member)as(Size&Dm&Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite Yo;[lia|pose proof(w2n_lt hp);lia]).
destruct(Ycpo s t hp fp sp v(bo+n2w j)%w Ms Ptr Order Room Run)as(_&_&_&_&Word);unfold Yj;rewrite Word;exact Cell.
- apply(Ycty t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Qsq.YcuE s t hp bs tab _(conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+exact(Yap _ _(proj1 QuJ.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bs")Ydu Ym3=true)_ _ Run).
+exact Dom.
+exact Byte.
+intros a _ Inside;destruct(Ycpo s t hp fp sp v a Ms Ptr Order Inside Run)as(_&_&_&_&Word);exact Word.
Qed.
End QS5.
Module QiG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW QoJ Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab.
Section Transactions.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition Ylp(s:state 64 F):=YJ1 s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.
End Transactions.
End QiG.
Module QHG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qc0 Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qck Qat QeW QaN.
Local Abbreviation builder:=BuilderKeyBuffer.
Section Run.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qc0.fresh_tx_call.
Definition YeXz(mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,w2n arr+128<=floor/\w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya2 mid bs pl rows n bo arr tx log(builder keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.
End Run.
End QHG.
Module Qw9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QEm QiG Qat QaN QHG.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeXz bo arr pl rows n bs cells).
Lemma YeY0(s t:state 64 F):mapped s ->Yl t=Yl s ->inv s ->inv t.
Proof.
intros M E(Out&C);split.
- exact(Ye5m s t bo arr(n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Out).
- intros c H;exact(Yx4 s t bo arr pl rows n bs c M E(C c H)).
Qed.
End Stages.
End Qw9.
Module QD1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ QbD QaN Qab.
Open Scope N_scope.
Local Opaque evaluate.
  Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variables(mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=if mark p then True else match p with|Seq a b=>Yea root start P a/\spine_ok b|Dec _ _ _ b=>spine_ok b|DecCall k sh f args q=>YcQ root start P(DecCall k sh f args q)f args/\spine_ok q|_=>True end.
Theorem YeY1 u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros At Ok Ps.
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
End QD1.
Module QazA.
Import QP2 QaC QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QgU Qan QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import alignment.
Import Qa9 QbS Qha Qhk Qaa Qbn QlZ QacL QacO QacR Qcc Qao Q12 QNC Qaci Qkk QP2 Qacn Qaco QUq QZf Qbb Qaig.
Theorem YeY2 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (YYU j/\ j<>64/\ j<>184) ->YgA en(child+n2w j)%w ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ylg en msg x/\Ylg en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZI en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7v copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7x input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZJ en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ylg en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIp owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YTV en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QazA.
Module QazB.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QgU Qan Qag QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbA QcQ.
Import alignment.
Import Qa9 Qha Qhk Qaa QlZ Qcc Qao QkV Q5R QZf Q7l QNP QDf QNC Qcl QEj Qoo Qkk QazA QdY Qaig.
Theorem YeY3 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->Ynv j ->YgA en(child+n2w j)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:YYU j/\ j<>64/\ j<>184)by(unfold Ynv in J;unfold YYU;cbn;intuition lia).
destruct(YeY2 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Safe OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(unfold Ynv in J;intuition lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QazB.
Module QazC.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgj QaX QG.
Import SourceSemantics.
Import QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qha Qhk Qaa QlZ Qcc Qao QkV QDf Qkk QdY Qlu QazB QbI.
Theorem YeY4 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->YgA en(child+n2w 8)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yad en child ->Yad ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Yjm en ended child);[| |exact Buf].
- apply(Yb69 YaL en ended(YdK false rv));[exact(YJ _ _(YJ _ _ Cs _ _ Sys)_ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(YeY3 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp&sp&Fp&Sp&Bound) &Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold Ynv in J;rewrite Yo in Bound|- *by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End QazC.
Module QazD.
Import Qbs QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
End QazD.
Module QazE.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qah QbK QhK Qac Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QaMx.
Import QyQ Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qah QbK QhK Qac QFK Qxe QZE QWs Qai QaP QaN QBb QSk QaG Qfp Qao QCX Qfx QND QrA Qaid QbI.
Theorem YeY5 input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Yjj s child rec.
Proof.
intros D start U P Site Time.
destruct(Ydez input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yd7M start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick;pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZ9 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Buf).
destruct S as(Es&_);change(YE(Yl s)child)in Es;rewrite End in Es;change(YE z child)in Es.
unfold YE in Es;rewrite Active in Es;injection Es as<-.
change(Yad(Yl s)ch);now rewrite End.
Qed.
End QazE.
Module QazF.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qah QbK QhK Qac Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QaMx.
Import QyQ Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qah QbK QhK Qac QFK Qxe QZE QWs Qai QaP QaN QBb QSk QaG Qfp Qao QCX Qfx QND QrA Qaid QbI Qet.
Theorem YeY6 input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Yjj s child rec/\ Yj s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(Ydez input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yd7M start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick;pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZ8 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Zero&Buf).
pose proof S as(Es&_);change(YE(Yl s)child)in Es;rewrite End in Es;change(YE z child)in Es.
unfold YE in Es;rewrite Active in Es;injection Es as<-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(Yad(Yl s)ch);now rewrite End.
- change(Yj(Yl s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
End QazF.
Module QazG.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QbL Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaG Qcp Qhx Qcf Qcz QaI QaN QaD.
Lemma YeY7 {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->caller_path(YkW "frame_start")Yce u prepared s ->Ya6 u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YV0 s last rec C R Snap)as(G&Keep).
apply(YiC last u ev rec(eq_sym Same)).
assert(W:forall i,i<=232 ->Yj last ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YE in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
Qed.
End QazG.
Module QazH.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qee ProtectedGlobal QQ.
Import Parameters.
Import Qcp Qhx Qcf Qcz QaI QaN QaD QazG QdY QrA QoV.
Lemma YeY8 {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Yjj s ev rec ->caller_path(YkW "frame_start")Yce u prepared s ->Yjj u ev rec.
Proof.
intros C Fr Gap(Stack&Buf)Path;split;[exact(YeY7 s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev&R&_);destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YV0 s last rec C R Snap)as(G&Keep).
apply(Yed last u ev(eq_sym Same));apply(Yjm s last ev);[now rewrite G| |exact Buf].
intros i I;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
unfold Ynv in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma YeY9 {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjj s ev rec ->Yko s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->Yjj t ev rec.
Proof.
intros M Fr Gap(Stack&Buf)Quiet Run;split;[exact(YdAS s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev&Cur&Em&_);exact(Ydc8 s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
Qed.
End QazH.
Module QazI.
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
Import QyQ.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ QbL Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qee ProtectedGlobal QQ.
Import Parameters.
Import Qf0 Qhx Qcf Qcz QaI QaN QaD Qet.
Lemma YeYA {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkW "frame_start")Yce u prepared s ->Yj u ev 32=Yj s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YV0 s last rec C Cur Snap)as(G&Keep).
unfold Yj;rewrite<-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YeYB {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t child 32=Yj s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(Yd8N s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End QazI.
Module QazJ.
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
Import Qaj Qab QT QN Qa7 Qau Qaa Qag Qav Qch QcK QCd Qf0 QfX Qqh Qd3 QzL Qhj Qcc QbL Qee QQ QaI Qao QJ.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Example frame_start_ws:forallb(Qag.entry_ok(strlit "ws")Ynm)(functions guestAst) &&Qag.keeps_key(strlit "ws")Ynm(Yh guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YeYC {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yap _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qch.callees(Yoy f))a)acc acc)end.
Definition YeYD:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition YeYE f:=existsb(fun h=>bool_decide(h=f))YeYD.
Example exc_cur_cont:forallb(Qag.entry_ok(strlit "cur_cont")YeYE)(functions guestAst) &&Qag.keeps_key(strlit "cur_cont")YeYE Ynl=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qag.entry_ok(strlit "heap_ptr")YeYE)(functions guestAst) &&Qag.keeps_key(strlit "heap_ptr")YeYE Ynl=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YeYF {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd4 child ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8L s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8L s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:empty_word st)by(unfold empty_word;rewrite Gst;exact Empty).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall key,Qag.keeps_key key YeYE Ynl=true ->forallb(Qag.entry_ok key YeYE)(functions guestAst)=true ->FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(Yap _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+intros a La.
assert(Act:Ycyk st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:Ye3 child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ycym st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_&_&Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb&Cb&Hb).
destruct(YK6 before last rec ret Cb Tail)as(Gl&Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_&Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
  Definition YeYG {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\ FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\ memaddrs y=memaddrs x/\be y=be x.
End QazJ.
Module QazK.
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
Import QasT Qar Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab Qac QU Qad Qatf Qaup Qauu Q4D Qate Qauj QeJ Qdr Qct QF9 Qav5 Qat3 Qeg.
Open Scope N_scope.
Lemma YeYH {F}(en:state 64 F)hp tab key segments records zones cell:YcV en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcJ key 20 x ->exists b len,segments b len/\YA b len x) ->YcI segments records zones cell 8 ->Ye8D en(Yi6 cell(memory en cell)).
Proof.
intros Cat Al(Lo&Hi)K Fit Q Cell.
destruct(Ye8I en hp tab segments records zones Cat)as(H&Name&Base&Ix&Bounds&Resident).
destruct(Ye9d _ _ _ _ _ cell Cell ltac:(unfold YA;lia))as(Covered&Away).
exists hp,tab,key,segments,(YMf records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p&n&Known&Range);specialize(Bounds p n Known);unfold YA in Range;lia.
Qed.
Theorem YeYI {F}(start en b u z:state 64 F)cell hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall x,YcJ key 20 x ->exists b len,segments b len/\YA b len x) ->YcI segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=Yi6 cell(memory u cell)).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye50)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QF9.YOU)by(cbn[QF9.YOU map List.In]in*;tauto).
pose proof(Ye6p f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCK en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCL en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCM en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCN en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(YeYH u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8D x frame)by(intros x Here;exact(YeBj cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeBc false)x ->Ye8B x frame)by(intros x Here;apply Ye8E;exact(YeBj cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeBr start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run cell eq_refl).
intros x Here;exact(YeC3 cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QazK.
Module QazL.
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
Import Qar Qae Qau QaP QbT QcA QG QQ QT QN QJ Qab QU Qdr Qav5 Qeg.
Open Scope N_scope.
Import QazK QaQ QHM Qa0 QaT QbA Qat QaL QdZ Qcv QZ.
Theorem YeYJ {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YZ u bs tx msg fence first owns ->Yzq u bs pl rows n bo arr tx log buf cell dir floor packet bytes -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
destruct Cat as(h&seg&rec&zones&old&fresh&ix&Ptr&Dir&Block&Rows&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(_&_&Protected&_).
refine(YeYI start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia)_ Protected).
intros key K;destruct(Index key K)as(r&h& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 u h hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r In p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YA in*;lia].
Qed.
End QazL.
Module QVz.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq QdG Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl Qf9 Qar QdZ QoE Qjj Qc5 Qp2 Qr1 QDN Qmp QB2 QaT Qath Qdr QeJ Qeo Qau.
Definition YeYK(segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b/\len=n).
Lemma YeYL {F}(s:state 64 F)hp tab size stride segments(records:word 64->Prop)b len:w2n b+len<=w2n tab ->Yon s hp tab size stride segments(fun _ p=>records p) ->Yon s hp tab size stride(YeYK segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,YdT s tab ks ns ord pos size stride cap ->Ywa segments tab stride ks ns ord cap ->Ywa(YeYK segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T&NN&O) &K&KN&_);unfold YoF;repeat split;left;lia. }
destruct Old as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _(proj1(proj1 Ready))Apart)(conj Ready Rest))|].
destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x(or_introl Q)Cell).
Qed.
Theorem YeYM {F}(s:state 64 F)hp directory segments records zones floor b len:YcV s hp directory segments records zones ->YwS directory records zones floor ->88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->let more:=YeYK segments b len in YcV s hp directory more records zones/\YcI more records zones b len.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)(Tab&Rs&Zs)Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(YeYL s hp directory 20 24 segments records b len ltac:(lia)Index)|].
refine(Ye8K s s hp hp segments more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+intros ad R;right;specialize(Rs ad R);lia.
+intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End QVz.
Module QMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QbG QQ Qby QbE QaX QG.
Import SourceSemantics.
Import Qac QaT QG.
Local Opaque guestAst Yi.
Import QdT Qb2 QaJ QeO Qdz Qab QcY.
Local Definition YeYN(p:prog 64):=match p with|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "history_storage_address") |_=>false end.
Local Definition YeYO:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route YeYO YeYN YaO YgE.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YZl {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YgE s ->exists b ret,reached QG.entry_call start YaO b/\evaluate(YjN,b)=(None,ret) /\ reached YaO b YgE s/\Yl s=Yl ret/\clock s<=clock ret/\ FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(YeO _ _ _ _ _ _ history_invocation_parent(proj1 M)At)as(b&B&Path).
pose proof(YdG _ _ _ _ _ Path)as Whole.
destruct Path as(q&a& [= <-] &E1&q2&b0& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(YjN,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(YCd,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached QG.entry_call start(Seq YCd Yjo)b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq YgE YhP)c YgE t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_&Eq)|(Bad&_)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](YLK[seq_first]YeYN)YaO Yjo)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]YaO b Yjo c)by(exists Yoh,a;split;[reflexivity|split;[exact E1|]];exists(Seq YCd Yjo),b0;split;[reflexivity|split;[exact E2|]];exists Yjo,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(YmY _ _ _ _(strlit "pl")_ _ U eq_refl(proj1(path_mapped _ _ _ _ M B))Pre)as Pl.
pose proof(YDy(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))b0 _ _(proj1(path_mapped _ _ _ _ M AtC))Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(YBs _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End QMV.
Module QWd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QVz QeJ Qog Qdr QaP Qeo.
Lemma YeYP parts records zones prefix len b bytes:YcI parts records zones b bytes ->YcI(YeYK parts prefix len)records zones b bytes.
Proof.
intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma YeYQ {F}(s:state 64 F)hp tab parts records zones floor cell:YcV s hp tab parts records zones ->YwS tab records zones floor ->104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->let more:=YeYK parts(n2w 88) (w2n cell+8-88)in YcV s hp tab more records zones/\YcI more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(YeYM s hp tab parts records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia)Limit)as(D&Cover).
set(more:=YeYK parts prefix len)in*.
assert(Cell:YcI more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_&R&Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem YeYR {F}(s:state 64 F)bo arr pl rows n bs pivot cell:YbR s bo arr pl rows n bs pivot ->104<=w2n cell ->w2n cell+8<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(Pay&Journal&Index&hp&tab&parts&records&zones&buf&floor&Dir&Views&Floor&Bound&Key&End&Block&_&Buf&Sk)Low High.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
set(more:=YeYK parts prefix len).
destruct(YeYQ s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D&Cell).
assert(V:Y4U s hp bs more records zones).
{ destruct Views as(B&Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply YeYP;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply YeYP;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(YeYP _ _ _ prefix len _ _ Block)(conj Cell(conj(YeYP _ _ _ prefix len _ _ Buf)(YeYP _ _ _ prefix len _ _ Sk)))).
Qed.
End QWd.
Module QazM.
Import Base Classical.
Import words.
Import panSem.
Import QWd QVz QeJ QkZ QeW QHM.
Open Scope N_scope.
Lemma YeYS parts records zones bs tx buf pivot cell:let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=YeYK parts p n in YTm parts records zones bs tx buf pivot ->YcI more records zones cell 8 ->YTm more records zones bs tx buf cell.
Proof.
intros p n more(B&T&_&Buf&Key)Cell;unfold YTm.
exact(conj(YeYP _ _ _ p n _ _ B)(conj(YeYP _ _ _ p n _ _ T)(conj Cell(conj(YeYP _ _ _ p n _ _ Buf)(YeYP _ _ _ p n _ _ Key))))).
Qed.
Theorem YeYT {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:Yzq s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->104<=w2n cell ->w2n cell+8<=floor ->Yzq s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=YeYK parts p n).
destruct(YeYQ s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D&Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply YeYP;exact(Sep r Member q k Seg).
- intros q k Seg;apply YeYP;exact(SI q k Seg).
- exact(YeYS _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply YwD;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End QazM.
Module QazN.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qae Qa0 Qde QbA QaT Qbk QZ QG QJ Qab QU QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS Qnl QdZ QaDt.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6i Qab QavE QPY QfA Qawd QaL.
Theorem YeYU {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder msg fence first:code initial=Yi ->reached QG.entry_call initial YcB x ->List.In(f,body)Ysk ->reached YcB x body u ->Ya u(strlit "addr")addr -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log builder msg fence first ->exists hp r,Yn x hp/\Ybj x hp r/\Yj x tx 16=Word(Yq r) /\ Yav r=20/\Yca 20(YV r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(YeCy initial x u f body addr C Start Target At K)as(item&finish&aw&i&value&Aw&T&I&Call&Frame).
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybo x tx _ _ spec Rows Member)as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yj x tx 16=Word(Yq r))in Field;change(Yav r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Frame).
pose proof(YeFd x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Frame))as Classified.
assert(Name:aw=Yq r)by(pose proof(Captured aw Aw);congruence).
destruct(Ybko item finish(Yq r)i _ _ ltac:(now rewrite<-Name)I Classified Call)as[Bad|(key&val&E&Fit&Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End QazN.
Module Q6l.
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
Import Qae Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ Qa0 QaT QbA Qat QaL Qcv QZ QfA.
Definition YnW {F}(x u:state 64 F)tx:=Yj u tx 16=Yj x tx 16/\forall aw,Yj x tx 16=Word aw ->forall off,List.In off[0;8;32;40;48;80] ->Yj u aw off=Yj x aw off.
Lemma YeYV {F}(x u:state 64 F)bs tx msg fence first owns:YZ u bs tx msg fence first owns ->YnW x u tx ->forall h r,Yn x h ->Ybj x h r ->Yj x tx 16=Word(Yq r) ->Yav r=20 ->exists top,Ybj u top r/\Yj u tx 16=Word(Yq r).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_) (Slot&Fields)h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:Yq q=Yq r)by congruence.
assert(D:YC0 u(Yq r)=YC0 x(Yq r)).
{ unfold YC0,YPF;repeat rewrite(Fields _ Aw)by(cbn;tauto);reflexivity. }
assert(q=r)by(rewrite<-(Yrl u top q Q),Address,D;exact(Yrl x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End Q6l.
Module QazO.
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
Import Qar Qaa Qau QaP QT QJ Qab QeJ Qdr Qav5 Qeg.
Open Scope N_scope.
Import QHM Qa0 QaT QbA Qat QeJ QZ.
Lemma YeYW parts records zones base len cell:YcI parts records zones base len ->YA base len cell ->YcI parts records zones cell 8.
Proof.
intros((q&cap&Known&Lower&Upper) &Recs&Lists)(L&H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold YU in*;lia.
Qed.
Definition YeYX {F}(s:state 64 F)tx(cell:word 64):=cell=(tx+n2w 16)%w \/exists aw off,Yj s tx 16=Word aw/\List.In off[0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma YeYY {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:Yzq s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->YeYX s tx cell ->Yzq s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Field.
destruct Regions as(Bs&Tx&Pivot&Buf&Key).
assert(Slot:forall b len off,YcI parts records zones b len ->off+8<=len ->YcI parts records zones(b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(YeYW _ _ _ b len _ Protected).
destruct Protected as((q&cap&Known&L&E) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known)as(Q&Size&Top).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:YcI parts records zones cell 8).
{ destruct Field as[->|(aw&off&Row&Off& ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybo s tx _ _ spec T Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj s tx 16=Word(Yq q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _(Sep q In _ _(or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End QazO.
Module QazP.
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
Import Qar Qau QaP QbT QcA QG QQ QT QN QJ QY Qab QU Qad QeJ Qdr Qct Qav5 Qat3 Qeg.
Open Scope N_scope.
Import QazK QaT Qat QeJ QazO Qav6 QPY Qie.
Theorem YeYZ {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcJ key 20 a ->exists base len,parts base len/\YA base len a) ->exists top more rs zs,w2n hp<=w2n top<=w2n Yy/\YpS hp parts records zones more rs zs/\ YcV z top dir more rs zs/\ forall base len a,YcI parts records zones base len ->YA base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Ysk));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd Y2G).
{ change(List.In cmd(map snd Ysk));apply in_map_iff;exists(f,cmd);auto. }
destruct(YeCO start en u z cmd hp dir parts records zones rv Body M Base Root(reached_trans _ _ _ _ _ _ Build At)Dir Al(proj2 Bound)ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(YeYI start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand(YeYW parts records zones p len a Region Within)).
Qed.
End QazP.
Module QVK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qks Qeh QDN QeJ Qar Qdr Qae QaP QQ QJ Qie.
Open Scope N_scope.
Theorem YeYa {F}(s t:state 64 F)hp top tab parts records zones packet bytes:YcV s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeE s hp tab parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->let more:=Yqg parts hp top in YcV t top tab more records zones/\YcI more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(Yp0 s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow))Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_&_&_&Bounds&_&Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q&cap&Known&Lower&Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.
Lemma YeYb {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:YcV s hp tab parts records zones ->YcI parts records zones packet bytes ->YpS hp parts records zones more rs zs ->YcV t top tab more rs zs ->YcI more rs zs packet bytes/\ forall b len,YeE t top tab more rs zs b len ->YU b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q&cap&Q&L&U);destruct D as(_&_&_&B&_);specialize(B q cap Q).
pose proof(YZd hp _ _ _ _ _ _ _ _ P ltac:(lia)Step)as Next.
split;[exact Next|];destruct Next as(Cover&Rows&Zones);destruct Final as(_&_&_&_&_&Cat).
exact(YCL t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End QVK.
Module Qj2.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import QeW Qau Qbh QbC Qa0 QeJ QcJ Qmv Qar Qfq Qae QaL QaT Qa7 QT QJ QZ QaP QbW Qeh Qbi Qiq Qdr Qbk QbA Qde Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QbC Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qbi Qbh Qbk QbA Qde Qa0 Qa7 QlK QkZ QHM Qie QBq.
Definition YVA {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes(extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzF ->Prop):Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcV s hp directory segments records zones/\ List.Forall2(YaU s bs)(block_rows++[YaJ])old/\ List.Forall2(YaU s tx)tx_rows fresh/\ Ydc s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)) ->YaC s hp r) /\ (forall r,List.In r(old++fresh) ->YuP segments records zones r) /\ FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) /\ Yav index=28/\w2n arr+128<=w2n(Yq index) /\YaC s hp index/\ Yau(YNZ bs tx(old++fresh))index/\Yau(fun b len=>b=buf/\len=64)index/\ YuP segments records zones index/\YwS directory records zones floor/\floor<=w2n hp/\ YTm segments records zones bs tx buf cell/\extra hp segments records zones/\ (forall b len,YV index b len ->YU b len packet bytes).
Theorem YeYc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzF ->Prop):YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall hp parts records zones old fresh,YcV s hp dir parts records zones ->YTm parts records zones bs tx buf cell ->List.Forall2(YaU s tx)tx_rows fresh ->Ydc s hp(YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YuP parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ YpS hp parts records zones more rs zs/\ YcV t top dir more rs zs/\ (forall base len a,YcI parts records zones base len ->YA base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YVA t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcI parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcI parts records zones b len ->YcI more rs zs b len).
{ intros b len R;exact(YZd hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaC s hp r ->YuP parts records zones r ->YaC t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply Yls;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(Ye9F hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition Ym1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun _ parts records zones=>YcI parts records zones packet bytes).
Lemma YeYd {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover&Rows&Zones);destruct Dir as(_&_&_&_&_&Cat).
exact(YCL s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End Qj2.
Module QVq.
Import Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qey Qab QJ QaL Qae Qad.
Open Scope N_scope.
Import Qbi Qbh Qbk QbA Qde Qa0 Qa7 QaQ QaT.
Theorem YAc {F}(s:state 64 F)bs tx msg fence first hp owns:YZ s bs tx msg fence first owns ->Yn s hp ->exists old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old/\ List.Forall2(YaU s tx)tx_rows fresh/\List.Forall2(YaU s msg)message_access_rows warm/\ Ydc s hp owns((old++fresh)++warm) /\forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists old,fresh,warm;refine(conj Block(conj Tx(conj Warm(conj Gr _)))).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QVq.
Module Qwj.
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
Open Scope N_scope.
Import alignment.
Import Qau Qbh QeJ Qar Qfq QaL QaC QaT Qa7 QT QJ QaP Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qab QJ QaL Qar.
Open Scope N_scope.
Import Qbh QbA Qa7 QpU QlK QkZ Qie QBq Qoq.
Definition YBO {F}(s:state 64 F)hp parts records zones msg:=YcI parts records zones msg 176/\ exists warm,List.Forall2(YaU s msg)message_access_rows warm/\ forall r,List.In r warm ->Ybj s hp r/\YuP parts records zones r.
Lemma YeYe {F}(s:state 64 F)hp parts records zones msg:YBO s hp parts records zones msg ->forall warm,List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj s hp r) ->forall r,List.In r warm ->YuP parts records zones r.
Proof.
intros(_&ws&W&Group)warm B Ready r I.
assert(ws=warm)by(exact(YhR s hp hp msg _ _ _ W B(fun r J=>proj1(Group r J))Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem YeYf {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcV s hp dir parts records zones ->YpS hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YBO s hp parts records zones msg -> (forall b len a,YcI parts records zones b len ->YA b len a ->memory t a=memory s a) ->YBO t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Keep.
assert(Below:forall b len,YcI parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcI parts records zones b len ->YcI more rs zs b len).
{ intros b len R;exact(YZd hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(fun b len a Seg=>Keep b len a(Sep b len Seg))).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qwj.
Module QazQ.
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
Open Scope N_scope.
Import alignment.
Import Qau Qbh Qa0 QeJ Qar Qfq Qae QaL QaC QaT Qa7 QT QJ QaP QaQ Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qab QJ QaL Qar Qae Qad.
Open Scope N_scope.
Import Qbh Qbk Qa0 Qa7 QaQ QpU QlK QkZ QBq QVq.
Theorem YeYg {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg parts records zones old fresh:YZ s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Ydc s hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuP parts records zones r) ->YcI parts records zones bs 80 ->YcI parts records zones tx 72 ->YcI parts records zones msg 176 -> (forall warm,List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj s hp r) ->forall r,List.In r warm ->YuP parts records zones r) -> (forall b len a,YcI parts records zones b len ->YA b len a ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os&fs&ws&Block&Tr&W&Gr&Recover).
assert(Part:forall r,List.In r(os++fs) ->Ybj s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a[C|[C|[C|(r&b&len&I&Seg&C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot b len Seg).
Qed.
End QazQ.
Module QazR.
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
Import Qar Qae Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU QeJ Qdr Qct Qav5 Qeg.
Open Scope N_scope.
Import QaQ Qa0 Qbh QaT Qat QeJ Qbk QaL QPY QazP QfA QazQ QlK QaC Qag QgF Qaq Qci Qcg QG QuJ Qa8 Qyj.
Theorem YeYh {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YZ u bs tx msg fence first owns ->YcV u hp dir parts records zones ->sourceBase<=w2n hp ->List.Forall2(YaU u bs)(block_rows++[YaJ])old ->List.Forall2(YaU u tx)tx_rows fresh ->Ydc u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuP parts records zones r) ->YcI parts records zones bs 80 ->YcI parts records zones tx 72 ->YcI parts records zones msg 176 -> (forall warm,List.Forall2(YaU u msg)message_access_rows warm -> (forall r,List.In r warm ->Ybj u hp r) ->forall r,List.In r warm ->YuP parts records zones r) -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcJ key 20 a ->exists base len,parts base len/\YA base len a) ->YZ z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At))as Here.
pose proof(YJ _ _(proj1 M)_ _ Here)as Code.
assert(Safe:Yg2 cmd=true/\keeps_key(strlit "bs")Ydu cmd=true/\keeps_key(strlit "ts")YA7 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure&Block&Tr).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&TxEnd&Fence&After&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(stop&more&rs&zs&Grow&Step&End&Keep).
assert(Range:YgD u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(cmd,u)Here Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
pose proof(proj1 End)as Final;unfold Yn in Final;rewrite Final in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YeYg u z bs tx msg fence first hp stop owns reg parts records zones old fresh Tables Ptr Final Align Grow(Yap _ _(proj1 block_pointer_after_init)(cmd,u)Code Block _ _ Run) (Yap _ _(proj1 message_transaction_pointer)(cmd,u)Code Tr _ _ Run)Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End QazR.
Module Qfi.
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
Import Qar Qae Qau QaP QbT QcA QG QQ QT QN QJ Qaf QY Qab QU QeJ Qdr Qct Qav5 Qeg.
Open Scope N_scope.
Import QaQ QHM Qa0 Qbh QaT QbA Qat QeJ QaL QdZ Qcv QZ Q6l QPY Qj2 QVK QazP Qauv QfA QbW QazN Qag Qwj QazR QlK.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=YZ s bs tx msg fence first owns/\YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\YBO s hp parts records zones msg).
Lemma YeYi {F}(u:state 64 F)tx hp old fresh reg parts records zones:List.Forall2(YaU u tx)tx_rows fresh ->Ydc u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuP parts records zones r) -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcJ key 20 a ->exists base len,parts base len/\YA base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r&h0& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yj u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 u h0 hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r Iq p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YA in*;lia].
Qed.
Theorem YeYj {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)) ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low(Tables&Cat)Index.
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeYi u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(Bs&Tr&_).
eapply YeYh;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(YeYe _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yaf false)YeC6 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply YeYc;[exact Cat|exact Dom|exact Byte|exact(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(YeYb u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeYf u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
Theorem YeYk {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
refine(YeYj start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(YeYV x u bs tx msg fence first owns(proj1 Cat)Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
Qed.
Theorem Y0b {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YZ s bs tx msg fence first owns/\Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|apply YeYd];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qfi.
Module Q9f.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbM Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq Qfi Qwj QVq Qoq.
Theorem YeYl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcI parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcV t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCL s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydn s hp index b k Ready S);lia. }
assert(HeatT:YBO t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Q9f.
Module QazS.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qa0 Qfq QaT Qa7 QT QJ QZ QaP Qbi QaQ Qiq Qdr QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq Qab QJ.
Open Scope N_scope.
Import Qbi QbA Qa0 Qa7 QaQ QkZ QBq.
Definition YeYm {F}(s t:state 64 F)tx(row:record_table):=Yj t tx(record_offset row)=Yj s tx(record_offset row) /\forall tab,Yj s tx(record_offset row)=Word tab ->forall off,List.In off[0;8;32;40;48;80] ->Yj t tab off=Yj s tab off.
Lemma YeYn {F}(s t:state 64 F)tx spec:Yl t=Yl s ->YeYm s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>Yj z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>Yj z tab i)E)]. Qed.
Lemma YeYo {F}(s u t:state 64 F)tx spec:YeYm s u tx spec ->YeYm u t tx spec ->YeYm s t tx spec.
Proof. intros(A&B)(C&D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma YMY spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma YeYp {F}(s t:state 64 F)bs tx msg fence first owns p len spec:List.In spec tx_rows ->YZ s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeYm s t tx spec.
Proof.
intros Ms;pose proof(YMY spec Ms)as Fit;intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&_&Rows&_&Group&_)Own Size Low Write.
split;[unfold Yj;apply Write;right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(Ybo s tx _ _ spec Rows Ms)as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yj s tx(record_offset spec)=Word(Yq q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YV q(Yq q)88)by(left;auto).
pose proof(YcF s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yj;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End QazS.
Module QazT.
Import Base.
Import words.
Import panSem.
Import QaT Qau QbA Qck Qar Qa7 Qaa QZ Qae QazS Qa0 Qab.
Open Scope N_scope.
Definition YeYq {F}(ref s:state 64 F)tx spec p:=Yj s tx(record_offset spec)=Word p/\ forall a,YA p 88 a ->memory s a=memory ref a.
Lemma YeYr {F}(ref s t:state 64 F)tx spec p:Yl t=Yl s ->YeYq ref s tx spec p ->YeYq ref t tx spec p.
Proof.
intros Same;change(YeYq ref(Yl s)tx spec p ->YeYq ref(Yl t)tx spec p);now rewrite Same.
Qed.
Lemma YeYs {F}(ref s t:state 64 F)tx spec p:List.In spec tx_rows ->w2n tx+72<=dimword 64 -> (forall a,YA tx 72 a \/YA p 88 a ->memory t a=memory s a) ->YeYq ref s tx spec p ->YeYq ref t tx spec p.
Proof.
intros Mem Bound Keep(Slot&Seen);split.
- unfold Yj in*;rewrite Keep;[exact Slot|left;unfold YA].
pose proof(YMY _ Mem);rewrite Yo by lia;lia.
- intros a C;rewrite(Keep a(or_intror C));exact(Seen a C).
Qed.
Lemma YeYt {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word p ->w2n tx+72<=w2n hp/\w2n p+88<=w2n hp.
Proof.
intros(h&os&fs&Ptr&_&_&_&TxFit&_&_&Bl&Tr&_&Gr&_)H Mem Slot.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact TxFit|].
destruct(Ybo s tx _ _ spec Tr Mem)as(xs&q&ys&Eq& (_&Q) &_).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L&_&Wide&Live).
exact(proj2(proj2(YhH s hp _ _ _ _ Live L Wide(Yq q)88(or_introl(conj eq_refl eq_refl))))).
Qed.
End QazT.
Module Q6S.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdg Qwi QaE QZ QaK QaT Qa0 Qck QazT Qaa Qae.
Import ListNotations.
Open Scope N_scope.
Definition YNj {F}(s:state 64 F)tx log address:=w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ Yj s tx 32=Word address/\Yao s address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yj s tx off=Word p/\Yej s p.
Theorem YeYu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:Ya2 s bs pl rows n bo arr tx log builder ->Yn s hp ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YNj s tx log address ->YNj t tx log address.
Proof.
intros Group Heap Dom Keep Keys(Addr&Before&Zero&Journal&Cap&Slot&Num&Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(YeYt s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx&Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->Yj t b off=Yj s b off).
{ intros b off Fit;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _(conj _(conj _(conj _(conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p&P&Root).
assert(Binding:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]]; [exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec&InR&E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(YeYt s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold Yej in*;rewrite Cell by lia;exact Root].
Qed.
End Q6S.
Module QazU.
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
Import Qbt QDc Qxh QnG QjL Qd1 QoN Qt2 QDE Qgm QaX QaN Qf1 Qba Qae Qbs QbW QjN QaI QZ QT2 QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavJ Qwi Qag.
Local Example wrapper_result_rollback_globals:forallb(fun k=>forallb(Qag.entry_ok k YdLv)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeYv {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybe s Ycl en/\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybe s YkY post/\Yl post=Yl mid/\ Ya post(strlit "out")packet/\evaluate(YkY,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yl t=Yl last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yg9 _ _ _ _(proj1 YrR)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route Ypg YhF s YdO route)in Steps.
destruct(YRG s route YdO msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQE(strlit "out")YdO ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDE route last packet msg(YJ _ _ C _ _ Visit)Out Arg(Ycyc route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykm _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YyV s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YMB s route YdO packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YA6 key(Reflected key In)s route YdO packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbJ _ _ _ _ Full).
- exact(QT2.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End QazU.
Module QazV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavN QaX QaI Qbt QjL Qat Qbs Qdi QbS Qacg QaC Qwl Qvc QZ QU Qab Qac QQ QJ Q6S QazU.
Open Scope N_scope.
Theorem YeYw {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNj s tx log address ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNj en tx log address/\ reached Ybe s Ycl en/\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaV en bs tx msg fence first(Yai owns packet stop) /\ Ygy en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaV mid bs tx msg fence first(Yai owns packet stop) ->Ygy mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV t bs tx msg fence first(Yai owns packet stop) /\ Ygy t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YeYv s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yo9 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDC s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Ycy4 s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeYu s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaV post bs tx msg fence first(Yai owns packet stop)).
{ change(YaV(Yl post)bs tx msg fence first(Yai owns packet stop));rewrite Post;exact Mt. }
pose proof(YBg mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeDO post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaV(Yl t)bs tx msg fence first(Yai owns packet stop));rewrite Final;exact Lt.
- exact(YBg last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QazV.
Module QazW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qch QcK Qwi Qag QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees(rounds:nat)(names:list funname):list funname:=match rounds with|O=>names|S n=>expand_callees n(List.fold_left(fun seen f=>List.fold_left(fun acc g=>if existsb(fun h=>bool_decide(h=g))acc then acc else g::acc) (callees(Yoy f))seen)names names)end.
Local Definition YeYx:=Eval vm_compute in expand_callees 12[strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f))YeYx.
Local Lemma YeYy:List.Forall(fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true/\ keeps_key k in_lookup(Yh guestFn_ext_code_of)=true) [journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.
Theorem YeYz {F}(s t:state 64 F)res key:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)YeYy key InK)as(Entries&Body).
exact(Yap _ _ Entries(_,s)C Body _ _ E).
Qed.
Theorem YeZ0 {F}(s t:state 64 F)res:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(YeYz s t res journal_key C E(or_introl eq_refl)). Qed.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaN QaX QaE QaP Qau.
Import Qm4 QaCl ProtectedGlobal Qag QaV.
Definition YeZ1(p:prog 64):=negb(Ybej p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition YeZ2:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition YeZ3:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition YeZ4:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma YeZ5:forall p,List.In p(YeI YeZ1 QG.entry_call) ->p=YeZ2 \/p=YeZ3 \/p=YeZ4.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in(YeI YeZ1 QG.entry_call)in exact xs) ->p=YeZ2 \/p=YeZ3 \/p=YeZ4).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition YeZ6(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=YbN.
Theorem YeZ7 {F}(start:state 64 F):code start=Yi ->YeZ6(globals start) -> (forall s,reached QG.entry_call start YeZ3 s ->YeZ6(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbN) -> (forall s,reached QG.entry_call start YeZ4 s ->YeZ6(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->forall p s,reached QG.entry_call start p s ->YeZ6(globals s).
Proof.
intros C Init Inc Dec;apply(Ybel[journal_key]YeZ6).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZ1 p=true)by(unfold YeZ1;rewrite Simple,Keeps;reflexivity).
destruct(YeZ5 p(Yc3 YeZ1 _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+rewrite evaluate_eqn in E;cbn[YeZ2 evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+destruct(Inc s R Inv)as(n&N&Fit);rewrite evaluate_eqn in E;cbn[YeZ3 evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(YbN)with 524288 in*;change(dimword 64)with 18446744073709551616;lia.
+destruct(Dec s R Inv)as(n&N&Pos);rewrite evaluate_eqn in E;cbn[YeZ4 evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m&Q&Fit);rewrite N in Q;injection Q as<-;change(w2n n-1<=YbN);lia.
- exact Init.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaN QaX QaE QaP Qau.
Import QaCl ProtectedGlobal Qag QaV.
Import Qlh QazX.
Definition cap_key:=strlit "journal_cap".
Definition YeZ8(p:prog 64):=negb(Ybej p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition YeZ9:prog 64:=Assign Global cap_key(Const(n2w YbN)).
Example capacity_writer:YeI YeZ8 QG.entry_call=[YeZ9].
Proof. vm_compute;reflexivity. Qed.
Definition YeZA(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=YbN.
Lemma YeZB {F}(start:state 64 F):code start=Yi ->YeZA(globals start) ->forall p s,reached QG.entry_call start p s ->YeZA(globals s).
Proof.
intros C Seed;apply(Ybel[cap_key]YeZA).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZ8 p=true)by(unfold YeZ8;rewrite Simple,Keeps;reflexivity).
pose proof(Yc3 YeZ8 _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[YeZ9 evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w YbN);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem YeZC {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YeZ6(globals t) /\YeZA(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(Ybeg _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End QazY.
Module QazZ.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qa7 Qab Qm4.
Import ProtectedGlobal.
Import QaD.
Import QaT.
Import Parameters.
Import Qc0 QcE Qax QaD Qbl.
Definition YeZD {F}(p:prog 64):=forall(s t:state 64 F)rv,evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma YeZE {F} p q:falls_through p=true ->@YeZD F q ->@YeZD F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(YaE p q s t rv Fall E)as(u&_&Run);exact(IH u t rv Run). Qed.
Lemma YeZF {F} x sh f es q:@YeZD F q ->@YeZD F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Rest& ->);exact(IH _ u rv Rest).
Qed.
Lemma YeZG {F}:@YeZD F(Yh guestFn_state_fresh_tx).
Proof.
unfold Yh;cbn[guestFn_state_fresh_tx body].
assert(End:@YeZD F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(YaE(Assign Global journal_key(Const(n2w 0)))_ st fin rv eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply YeZF|apply YeZE;[reflexivity|]].
Qed.
Lemma YeZH {F}(s t:state 64 F):code s=Yi ->evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&rv&fin&En&E&Frame&Loc).
destruct En as(vs&Args&L&Tick).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact(YeZG _ fin rv E).
Qed.
End QazZ.
Module Qaza.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QH2 QeW QvZ QvU Qeo Qeh Qdr Qat Qck Qay QDu Qez QFV QjH QcQ QaW Qab QhD QaY Qxv Qb7 Qah Qan QpQ Qai QaD QN QT QJ QU QQ QG Qac QY QEz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHC bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeZI {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,Yl y=Yl x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeDZ x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(ObserveMark x y block Map(conj Tables Catalog)Addr Mark SeenX)). }
destruct(YaE(Yd5 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnA opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd2x _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqj _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaE(Y9h true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Yj6 _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeZJ input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yl y=Yl x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeZI s t addr rv observe Frames ObserveMark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd5n input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeE en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvq en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCa input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeCd input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qaza.
Module Qazb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEz Qwl Qte Qfn Qaw QbB QH2 QeW Qbs Qdr Qat Qck Qay QDu QcQ Qab QhD Qb7 Qah Qan Qai QaD QN QT QJ QU QQ QG Qac QY Qaza Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHC bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeZK input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yl y=Yl x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwG in Run,Site,Witness.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeZJ bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Frames ObserveMark(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgK b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yab _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDD start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
End Qazb.
Module Qazc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QEz Qfn QH2 QeW Qdr Qat Qck Qay QDu QcQ Qab QhD Qb7 Qah Qan Qai QN QT QJ QU QQ QG Qac QY Qazb Qp8 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHC bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
Theorem YeZL input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yl y=Yl x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) -> (forall x y v,reached Yas out YsP x ->active_catalog x ->evaluate(YsP,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeZK bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsP,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeDg bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(ObserveCode code_entry post v(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yj6 _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qazc.
Module Qazd.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qbh Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qg0 QbA Qck Qj8.
Theorem YeZM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcJ key(record_key_size row)a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya2 t bs pl rows n bo arr tx log builder/\ (forall peer p a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->p<>tab ->YA p 88 a ->memory t a=memory s a) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(YcyV s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds).
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaU s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybo _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybo _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(YcxU s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(Ybo s tx _ _ peer Tx Mem)as(xs&q&ys&Eq& (_&Sl) &_).
change(Yj s tx(record_offset peer)=Word(Yq q))in Sl.
rewrite Sl in Cell;injection Cell as<-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite<-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yq q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qazd.
Module Qaze.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgK QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck QhH Qay.
Import alignment.
Import Qazd.
Lemma YeZN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ (forall peer p target a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->Yj s tx 40=Word target ->p<>target ->YA p 88 a ->memory t a=memory s a) /\ forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcJ addr(record_key_size row)a ->exists b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len/\YA b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YeZM en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peers&Words).
split;[change(Ya2(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(Yj s tx 40=Word(Yq item))in Field.
rewrite Field in Tar;injection Tar as<-.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(Yj(Yl en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qaze.
Module Qazf.
Import Base.
Import words.
Import panSem pan_commonProps.
Import Qck Qay1 Qa0 Qbk QZ QaT Qau.
Open Scope N_scope.
Theorem YeZO {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:Ya2 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->Yj s tx(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Diff Slot Cell.
destruct(YEH _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YEH _ _ _ j b Tr B)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Theorem YeZP {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:Ya2 s bs pl rows n bo arr tx log builder ->List.In a(block_rows++[YaJ]) ->List.In b tx_rows ->Yj s bs(record_offset a)=Word p ->Yj s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i&I);destruct(List.In_nth_error _ _ B)as(j&J).
destruct(YEH _ _ _ i a Bl I)as(u&U& (_&Su) &_).
destruct(YEH _ _ _ j b Tr J)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs&ys&Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2(map Yq xs)(map Yq(ys++fs))(Yq u)Unique).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End Qazf.
Module Qazg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QauW QhH Qaze Qck Qac QQ QT QJ QZ Qaa Qa0 Qar Qbb Qay QaT Qau Qazf QazS Qay1.
Open Scope N_scope.
Theorem YeZQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:let buf:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->List.nth_error tx_rows i=Some peer ->i<>4%nat ->Yj s tx(record_offset peer)=Word p ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->forall a,YA tx 72 a \/YA p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(YMY _ Member)as Off.
destruct(YeB1 s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&_)|(u&mid&At&Key&Gl&Dom&Byte&Around&Write&Final&_)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Y6M s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h&old&fresh&_&_&_&_&TxFit&_&_&_&Tx&_&Gr&_).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(YEH _ _ _ 4%nat codeSpec Tx eq_refl)as(row&AtCode& (_&Mark) &_).
change(Yj s tx 40=Word(Yq row))in Mark.
pose proof(YeZO s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(YEH _ _ _ i peer Tx Ix)as(q&AtPeer& (_&Pq) &_).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:YV q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ)buf 64 p 88(active_key_region bs pl rows n bo arr tx log builder)Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->Yj u tx off=Yj s tx off).
{ intros off H;unfold Yj;apply Around;right;rewrite Yo by lia;lia. }
pose proof(YeZN u mid bs pl rows n bo arr tx log builder Mu Gu ltac:(fold buf;pose proof(w2n_lt tx);lia)Key Write)as(_&Peers&Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+rewrite(Records tx 72 a(or_intror(conj eq_refl eq_refl))Rec);apply Around;right;unfold YA in Rec;lia.
+rewrite(Peers peer p(Yq row)a Member(eq_trans(Cell _ Off)Slot) (eq_trans(Cell 40 ltac:(lia))Mark)Ne C).
apply Around;unfold YA in C;unfold YU in Apart;lia.
Qed.
End Qazg.
Module Qazh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDu Qck Qa0 Qbk QaT QbC Qat Qab Qaz QQ QN QT QJ QZ Qau QbA QcJ QaK QU Qct Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH2 Qazd Qazf.
Theorem YeZR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf(block:bool)addr i peer p:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some peer ->i<>0%nat ->Yj s tx(record_offset peer)=Word p ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9h block,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ (forall a,YA p 88 a ->memory t a=memory s a) /\ (forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder M Group Ix Diff Peer Lo Near Addr Run.
set(row:=if block then YaJ else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaJ]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yao s base(record_offset row)(Yq r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybo s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybo s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YE4 kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDb s "bs" bs 72(Yq r)Bs Slot).
- exact(YDb s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YE3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:Yj en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,owns b len/\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yyk bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YeZM en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Headers&Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>Yq r).
{ destruct block.
- intros E;apply(YeZP s bs pl rows n bo arr tx log builder row peer(Yq r)p Group Member InP(proj2 Slot)Peer);symmetry;exact E.
- exact(YeZO s bs pl rows n bo arr tx log builder i 0%nat peer row p(Yq r)Group Ix eq_refl Diff Peer(proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End Qazh.
Module Qazi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QtZ QEz QeW Qdr Qat Qck Qay QDu Qab Qxv Qb7 Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY Qazb Qp8 Qazc QazT Qazg Qazh QaT Qau Qa0 QZ Qar Qa7 Qhu Qg5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHC bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
Theorem YeZS input ctxt s0 k out s t addr lower rv i spec p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->w2n bs<=w2n tx ->w2n bs<=w2n p ->Yj s tx(record_offset spec)=Word p ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YeYq s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(proj2(YeZL bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>YeYq s x tx spec p)D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(YeYr s x y tx spec p Same).
- intros x y block Map(G&_)A E Seen.
destruct(YeZR x y bs pl rows count bo arr tx log buf block addr i spec p Map G Ix Nr(proj1 Seen)Lo Near A E)as(_&Head&Record).
pose proof G as(h&os&fs&_&_&_&_&TxFit&_).
apply(YeYs s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a[C|C];[exact(Record tx 72 a(or_intror(conj eq_refl eq_refl))C)|exact(Head a C)].
- intros x y hp(G&_)H Keep Seen.
destruct(YeYt x bs pl rows count bo arr tx log builder hp spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeYs s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a[C|C];apply Keep;unfold YA in C;lia.
- intros x y val Here(G&_)E Seen.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))as Map.
destruct(YoU input ctxt s0 k out _ x D Out Here)as(owner&Bs&Sk).
pose proof G as(h&os&fs&_&_&_&_&TxFit&B&_);rewrite B in Bs;injection Bs as<-.
pose proof(Yv0 input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(YeYs s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(YeZQ x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia)ltac:(lia)Ix Nc(proj1 Seen)E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here(G&_)Ct E Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Visit)as Root.
destruct(YFp input ctxt s0 k out _ x D Out Visit)as(owner&nib&B&Nib&Nlo).
pose proof G as(h&os&fs&H&_&High&_&_&Bs&_);rewrite Bs in B;injection B as<-.
destruct(YeYt x bs pl rows count bo arr tx log builder h spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeYs s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(YkD x y a val(YJ _ _(proj1 M)_ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a/\w2n a+8<=w2n h)by(destruct C as[C|C];unfold YA in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia)Nib ltac:(lia)ltac:(lia)U P E Ct).
Qed.
End ExternalCode.
End Qazi.
Module Qazj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKk QEz QeW Qdr Qat Qck Qay QDu Qab Qb7 Qan Qai QN QT QJ QU QG Qazb Qp8 Qazc QaT Qau Qa0 QZ Qar Qa7 Qaa Qazi Qd9 QeE Qdg QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHC bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsP:= (Yh guestFn_get_code).
Theorem YeZT input ctxt s0 k out s t addr lower rv lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yj t tx(record_offset spec)=Word p/\Yej t p/\Yao t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(YcR1 s tx lo hi tx_rows spec(List.nth_error_In _ _ Ix)Fresh)as(p&stop&After& (Slot&Fit&keys&nodes&ord&half&Lay&_&Empty&_) &End).
destruct(YeZS bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot)Run Time)as(Found&Words).
assert(Word:forall off,off+8<=88 ->Yj t p off=Yj s p off).
{ intros off H;unfold Yj;apply Words;unfold YA;rewrite Yo by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold Yej in*;rewrite Word by lia;exact Empty.
- destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&Zero) &_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End Qazj.
Module Qazk.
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
Import Qol Qp8 QEz Qcb QeW Qck Qat Qai5 QHz QjD Qc0 QyB Qfn QavQ QavR QaY Qan Qb7 QG QN QT QJ Qaf QQ Qac QY Qai QU Qab Qah Qaw QtZ Qa9 Qa8 QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Import Qwi QazW QazZ Qag Qa8 QZ Qazj Qayw Qd9 Qde Qa0 QaE QeB Qdg QaK QaT.
Theorem YeZU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,w2n log+YP<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ (forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yj ready tx(record_offset spec)=Word p/\ Yej ready p/\Yao ready p 24(n2w 0)) /\ FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YlY ready/\ evaluate(YlY,ready)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yal bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya2 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeDW start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyP,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyP mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yh8 _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y9W input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6N start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(YoU input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yv0 input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTj true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeDk start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya2 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeDi bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHC bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeDl input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YeZ0 ent post _(proj1 Mm)Call).
exact(YeZH sys mid(YJ _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YTj true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YPm start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeVp start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")Ydu Qc0.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YeYz ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(Yap _ _ Fixed(_,sys)(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")Ydu Qc0.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbN))).
rewrite(YeYz ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(YeZT bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHC bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia) (Ybnb mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yal bs tx)by(unfold Yal;lia).
destruct(YHC bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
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
End Qazk.
Module Qazl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavS Qp8 Qcb Qwl Qck Qat QaC QEw QbW Qa9 Qb7 QR2 QLC QQa QQ5 Qby QjD QdR QaX Qba QT2 QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan Qvc QaK QZ QahZ QdT QbE QaiZ QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavT Qazk QazT QaE Qwi Qdg Qa0 QaT QazS Qaa.
Local Example system_constructor_rollback_globals:forallb(fun k=>tail_key_check k 6 YHh YlY) [journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeZV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first, (exists address,w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ Yj wrapper tx 32=Word address/\Yao wrapper address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p/\Yej wrapper p) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YhN wrapper/\ evaluate(YhN,wrapper)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya2 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc7 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygy wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeZU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&LogOrder&Journal&Cap&Headers&Zero&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd5s YHh YlY YhN ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd5w start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcxX input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QT2.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeD4 ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDC ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(Ycxc ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXG _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(YctR sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YmY _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZ4 start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yj wrapper tx(record_offset spec)=Word p/\Yej wrapper p/\Yao wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YeYt ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in*;rewrite Keep;[exact Slot|pose proof(YMY spec Mem);rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yej in*;rewrite KeepField by lia;exact Root|split].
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
End Qazl.
Module Qazm.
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
Import Qdi QbS QavT Qcb QaC Qck Qat Qqk QKi QmW QDf Qa9 QAf QbT Qbt QaI QfF QcW Qfn Qbc Qan Qb7 Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbJ QaW Qvc QaK QtL Q6S QazV Qazl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeZW input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNj process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Ycl process/\ evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeH before/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\ Yl before=Yl returned/\Yl fin=Yl last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yht process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya2 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc7 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygk process msg bs/\ Ygy process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->Ygy mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ Ygy returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeZV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJs start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd1g input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd65 input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfC val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeYw wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBg call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7u wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDl wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2B wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yht process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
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
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yj process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qazm.
Module Qazn.
Import Qbs Qae QPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfC Qgv Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qak Qbt Qfv QY QaN QQ QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QbJ Qao QcW QCX QdF QjJ Qaf Qfx Qek QY Qah Qai QaI QfQ Qfp Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmW Qxh QaX QZ Qck QLC Qa2 Qac QavX Q6S Qwi.
Local Definition YeZX:=YeDt++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key YeZX=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv QacD QlZ QacE QaC Qaw Qpj Qk6 QBb QjN Qfn.
Lemma YeZY input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yht s msg te ->Ya2 s bs pl rows n bo arr tx log builder ->YNj s tx log address ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycl s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yl t=Yl last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\Ya2 after bs pl rows n bo arr tx log builder/\exists hp,YNj after tx log address/\table_heap_frame s after hp hp/\(forall key,List.In key YeZX ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Ydq after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg9 _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b&z&Path&At&_&E).
destruct(Ysm _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykm _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb Ybpx L)as ->.
destruct(YfC v(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQH 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0d _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbRl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCk _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd1f s b msg Path Msg)as(Bm&Mem).
assert(Fb:Yht b msg te)by(unfold Yht,Yj in*;now rewrite Mem).
destruct(Yd1d input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YWU e mid _ Body)as Spent.
pose proof(Y5L start e(lower+1)M(Yab _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YHW e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&Hi&_).
pose proof(proj1(Ybph e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s root_open b)in Steps.
assert(Keys:forall key,List.In key YeZX ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbP key _(YbL key 10)YfJ Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YIJ _ _ _ _ _ _ _(YJ _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y7u s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(YeYu s after bs pl rows n bo arr tx log builder hp address G H(table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd6d s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Yd6c input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Qazn.
Module Q8i.
Import Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QfC Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbt QaN QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QbJ Qao QCX Qfx QaI Qfp Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QLC Qa2.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl&&call_global_check k(preserves_key k 10)YfJ.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbs QasR QavW QaN.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=Ye4v s bs bo out tab/\YeDs s bs bo out tab.
End Q8i.
Module Qazo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbz QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbf Qaj Qdu QbD Qbj Qaq Qac Qaf QfK Qba.
Definition Yqk leaf allow:=Ye9(fun q=>(arithmetic_read_only(arithmetic_reader 5)q||leaf q)%bool)(YFM allow).
Local Opaque arithmetic_reader arithmetic_read_only Ye9 Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->Yea root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcQ root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YeZZ p:Yqk leaf allow p=true ->Yea root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yea root start Lift p).
{ refine(Yzj root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+apply(Same x t);[exact(YdA _(Yb2 5)q Pure x t r(YJ _ _(proj1 mapped_start)_ _ At)E)|exact L].
+assert(Px:P x)by(apply Get;[exact(YbJ _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D&B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb2 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qazo.
Module Qazp.
Import Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QfC Qgv Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbt QaN QaI QJ Qf1.
Local Opaque Ybe YdO YkY evaluate Yi guestAst.
Import QbJ Qao QCX Qfx QaI Qfp Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QLC Qa2.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl&&call_global_check k(preserves_key k 10)YfJ.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbs QaN Q8i.
End Qazp.
Module Qazq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import QasP Qeg Qgq Qhl Qf1 QaI Qbs Qao.
Import QEj Qhk Qn5 ProtectedGlobal.
Definition YeZa(q:prog 64):=match q with Store a e=>YbRM a e|_=>false end.
Local Opaque YaL evaluate Yi.
End Qazq.
Module Qazr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import QasP Qeg Qgq Qhl Qf1 QaI Qao Qn5.
Import ProtectedGlobal Qbs.
Import QJ Qfx Qfp.
Lemma YeZb {F}(s:state 64 F):reached YaA s preparation s.
Proof.
assert(Site:reached YaA s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qazr.
Module QWj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG Qaz QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qnm Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ QU QaL QwT Qiq QaE Qad Qbb QbJ QHu QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qaz Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qaz Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl Qm4 QjZ QCy SiteTracker Qac.
Import QHu Qab Qau QcI QPQ QaL Qiq QQ QaD QQT QqV QQw QKv QRS QkU QwT QJU QDz Quw QOV QaP QPg QJe QtC QSc QQD QRN QR8 QSn QPH QRp QSp QSr QRB QSy QSC QL1 QR5 Qon QQU.
Local Opaque Yi guestAst evaluate.
  Theorem YeZc {F}(s t:state 64 F)r hp key value ret:YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpJ(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(table_stride r)key(Yav r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yav r'=Yav r/\table_stride r'=table_stride r/\YaR t stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YpM s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeIE s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _))))))); [exact(Yrr t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeWi t X r hp stop ns ord AX BX Grown).
Qed.
Import QR6 QSz QwT.
  Theorem YeZd {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (exists top z fin,evaluate(YGG,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaR s hp outer ->YlH s log(w2n nj)hp outer ->YlH z log(w2n nj+1)top outer) /\ Yyc s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yyc s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuG en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz&Vz)QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yde s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeUp s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YGG in Ev.
destruct(YaE(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeXM z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbM _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeWU in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in*.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YuG en tx log).
{ refine(YeXI s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:Ya en(strlit "value")value)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeXK en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yyc s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(YeWV _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem YeZe {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yyc s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuG en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yde s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeXU root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as(top&z&fin&Site&Ev&Frame&_&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA).
apply(YeZd Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QWj.
Module Qazs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL Qiq QaE Qad Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QaL QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QjZ QCy QRp QTo QAx QQU Qar Qbs.
Local Opaque Yi guestAst evaluate.
  Definition YeZf {F}(s:state 64 F)(bs tx msg log a:word 64):=YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YP a \/exists hp r b len,Yn s hp/\Ybj s hp r/\YV r b len/\YA b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YeZf s bs tx msg log a ->memory t a=memory s a.
  End Foot.
End Qazs.
Module QSq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL Qiq QaE Qad Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import Qey QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker QAH.
Import Qab Qau QaC QcI QPQ QaL QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QjZ QCy QRp Qazs QTo QAx QQU Qar Qbs Qey Qbi.
Local Opaque Yi guestAst evaluate.
  Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first kbuf:word 64)(r:table_instance):= (exists hp old fresh warm L,YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ YuZ s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)) \/ (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yj s tx off=Word(Yq r) /\YaR s hp r) \/ (exists hp outer rws,Ynr s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
  Definition YeZg {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first kbuf a:word 64):=YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YP a \/exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r/\YV r b len/\YA b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YeZg s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma YeZh r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->YA b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem YeZi L:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuZ s bs pl rows n bo arr tx log builder msg fence first L ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ YuZ t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Yde s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:YgV t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrP s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(YeZh r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydc t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(YeZh r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yde t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yy3 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yy3 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yy3 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
  End WFoot.
End QSq.
Module Qazt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq QaE Qad Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker QAH.
Import Qab Qau QcI QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QjZ QCy QRp QSq Qazs QTo QAx QQU Qar Qbs.
Local Opaque Yi guestAst evaluate.
  Definition YeZj {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):= (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yj s tx off=Word(Yq r) /\YaR s hp r) \/ (exists hp outer rws,Ynr s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YP a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,YeZj s tx log kbuf r ->YV r b len ->YA b len a ->memory t a=memory s a.
  End AFoot.
End Qazt.
Module Qazu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QbA Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 Qde QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qnm Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL Qiq Qad Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import Qey QaP QvH QoA Qbb QHr Qbk.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha Qa0 QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QaC Qbi Qcv QPQ QQT Qar QQw QRS Qbh QJU QPg.
Import QQD QRN QbA.
Import QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT Qa0 QTc QOV Quw Qey QTn QTo QjZ QCy QRp QR8 QDz QaL.
Local Opaque Yi guestAst evaluate.
  Theorem YeZk {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in YgV en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydc en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YA b len x ->memory fin x=memory en x) ->Yq r'=Yq r ->Yav r'=Yav r ->table_stride r'=table_stride r ->Ybj fin stop r' -> (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\ YuZ fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yq q=Yq r ->q=r).
{ intros q I E;exact(Ya8 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcF en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydc fin stop owns others).
{ apply(Yls en fin hp stop owns others(YxE en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:Ydc fin stop owns(r'::others)).
{ apply(YeWq fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YA b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YA in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeWw r r').
assert(UqO:forall q,List.In q old ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeWw;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeWw;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:YgV fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeWz en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeWy fin bs r r' _ old Bo UqO Ea Eb Es)(YeWy fin tx r r' _ fresh To UqF Ea Eb Es)(YeWy fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxE fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yq(rp x))Yq(fun q=>YeWx r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yde fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybj fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yy3 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yy3 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yy3 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxE fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeWx r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import QAx Qazt QSq Qar Qau Qae Qey Qbi QvH.
      Theorem YeZl {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in YgV en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydc en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(inners++items) /\Yq q<>Yq r/\YV q b len) ->YA b len x ->memory fin x=memory en x) ->Yq r'=Yq r ->Yav r'=Yav r ->table_stride r'=table_stride r ->Ybj fin stop r' -> (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\ YuZ fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yq q=Yq r ->q=r).
{ intros q I E;exact(Ya8 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcF en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydc fin stop owns others).
{ apply(Yls en fin hp stop owns others(YxE en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:Ydc fin stop owns(r'::others)).
{ apply(YeWq fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeWw r r').
assert(UqO:forall q,List.In q old ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeWw;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeWw;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:YgV fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeWz en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeWy fin bs r r' _ old Bo UqO Ea Eb Es)(YeWy fin tx r r' _ fresh To UqF Ea Eb Es)(YeWy fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxE fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yq(rp x))Yq(fun q=>YeWx r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Yde fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybj fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yy3 fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yy3 fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yy3 fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxE fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeWx r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Qazu.
Module Qazv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq QaE Qad Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker QAH.
Import Qab Qau QcI QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp Qxr QaT QTc QDz QOV Quw QTn QjZ QCy QRp QSq Qazs QTo QAx QQU Qar Qbs Qazt.
Local Opaque Yi guestAst evaluate.
  Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YP a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yq r) ->YaR s hp r ->YV r b len ->YA b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,Ygm rws ptr<->Ygm prior ptr) ->Yq outer=address ->Ynr s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->YV r b len ->YA b len a ->memory t a=memory s a.
  End AFoot3.
End Qazv.
Module Qazw.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qae QjI Qab Qbi QAH.
Import QaZ ProtectedGlobal.
Import QaT.
Import QGE Qaxc QaQ Qa0 Qa7.
Lemma YeZm {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->forall tab key,YwZ s tx(Yq outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds) (_&_&_&_&H&_&_&_& (R&_&Inner&_) &_)tab key Cases;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Cases as[(off&I&Slot)|[->|(src&I& <- &_)]].
- assert(Entry:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec&Isp& <-);destruct(YeJO s tx _ _ spec tab Tr Isp Slot)as(r&Ir& <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base&Width&Wide&Contents).
exact(proj2(proj2(YcF s hp _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl))))).
- exact(Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(Yjf s hp src _ _(proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qazw.
Module Qazx.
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
Import QQ Qaj Qbf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaN QaD QaX QaE QaP QwT Qau.
Import Qm4 QaCl ProtectedGlobal.
Import QazY Qaas Qaxi Qiq Qfn Qom Qbf Qaxf Qaj.
Definition YeZn(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w YbN).
Definition YeZo {F}(s:state 64 F):=FLOOKUP(globals s)cap_key=Some(ValWord(n2w YbN)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbN.
Lemma YeZp {F}(s u:state 64 F)(deleting:bool):code s=Yi ->YeZn(globals s) ->evaluate((if deleting then YeJa else QwT.journal_guard),s)=(None,u) ->YeZo s.
Proof.
intros C(cap&Cap&Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(YeJb s u cap C Cap Run))|exact(proj2(Yd2R s u cap C Cap Run))]. }
destruct Live as(n&N&Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma YeZq {F}(s t:state 64 F)rv:mapped s ->YeZn(globals s) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return rv),t) ->YeZo s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE QwT.journal_guard Y92 b last rv eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YeZo;rewrite<-G;exact(YeZp b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
Lemma YeZr {F}(s t:state 64 F)rv:mapped s ->YeZn(globals s) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s \/YeZo s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeJe _ _ b last rv Next Body)as[Same|(Visit&Work)].
- left;change(Yx(Yl t)=Yx s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(YaE YeJa Y00 b last rv eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YeZo;rewrite<-G;exact(YeZp b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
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
Import Qa7 Qau Qbl QT QU QQ QN Qhi Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QEc.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QIU QN4 Qfw Qag.
Lemma YeZs:forallb(entry_ok(strlit "journal_n")YTR)(functions guestAst) &&keeps_key(strlit "journal_n")YTR(YeG6(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeZt {F}(s t:state 64 F)r value key target query val:mapped s ->Ya s target(Yq r) ->Ya s query key ->Ya s val value ->evaluate(YeI9 target query val,s)=(None,t) ->exists en fin rv,reached(YeI9 target query val)s(Yh guestFn_jset)en/\Yl en=Yl s/\Yl t=Yl fin/\ Ya en(strlit "t")(Yq r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(Ydi s t None _ _ Run)as(body&ls&rt&rv&fin&Entry&Body&Frame&_).
pose proof Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T,K,V;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qazy.
Module Qazz.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaP Qae Qab QAH QKv QaE.
Import QaZ ProtectedGlobal.
Import QIl.
Import QaT.
Import QGE QaQ Qa7 Qazw Qaxt Qaxo.
Theorem YeZu {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->Yq fresh=hp -> (forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->Yj en(YhA log i)off=Yj s(YhA log i)off) ->mapped en ->Yn en alloc ->w2n alloc<=w2n Yy ->w2n log+YP<=w2n alloc ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->Ya en(strlit "t")(Yq outer) ->88<=w2n log ->YBA(Yh guestFn_jset)en log ->evaluate(Yh guestFn_jset,en)=(Some(panSem.Return ret),fin) ->YlH fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun(tab key:word 64)=>tab<>hp).
assert(Good:A(Yq outer)alloc).
{ pose proof(YeZm s bs tx hp log buf outer rows msg fence first owns Group Dir(Yq outer)alloc(or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in*;lia. }
assert(Past:Ytr en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key&Saved&Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(YeZm s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(YeK0 en fin alloc log n(Yq outer)ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top&z&Site&Hp&Grow&Al&After).
intros i Lt E;destruct(After i Lt)as(a&k&v&Tab&_&_&Distinct);rewrite E in Tab;injection Tab as<-;exact(False_rect _(Distinct Id)).
Qed.
End Qazz.
Module Qb00.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaN QaD QaX QaP QwT Qau.
Import Qm4 QaCl ProtectedGlobal.
Import QazX QLx Qiq Qom Qaxf.
Definition append_tail(deleting:bool):prog 64:=match(if deleting then YMH else YGG)with Seq _ tail=>tail|_=>Skip end.
Lemma YeZv {F}(s t:state 64 F)(deleting:bool)rv n:code s=Yi ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate((if deleting then YMH else YGG),s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then YMH else YGG)=Seq YeZ3(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(YaE YeZ3(append_tail deleting)s t rv eq_refl E)as(u&Inc&Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[YeZ3 evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _(@YvL F journal_key 16)_ Q(set_global journal_key(ValWord(n+n2w 1)%w)s)t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb00.
Module Qb01.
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
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaP Qae QjI Qab Qag QAH QaE.
Import ProtectedGlobal.
Import QY.
Import QaT.
Import Qa7 Qaxo Qazx.
Import Parameters.
Import Qazy QN4 QGh QAH Qag.
Theorem YeZw {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->Ynr s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->exists en fin top rv,mapped en/\reached Yqo s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\ Yn en top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) /\ FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbN/\ Ya en(strlit "t")(Yq outer) /\Ya en(strlit "key")addr/\Ya en(strlit "value")hp/\ YBA(Yh guestFn_jset)en log/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeZt mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqo s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBA(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YeZs as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeZq en fin rv Me ltac:(exists(n2w YbN);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yl en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _(conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(Yl en)=memaddrs s/\be(Yl en)=be s/\forall x,w2n x+8<=w2n hp ->memory(Yl en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End Qb01.
Module Qb02.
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
Import QU Qbc QaE QaZg Qaan QwT QaN QQ QJ Qab QN Qa1 Qae Qad.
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
Import Qbf QaD QT Qaar QU QaE Qiq QwT QQ QbJ QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau QcI.
Import Qaas Qaxl.
Lemma YeZx {F} root(start s t:state 64 F)hp log n outer x y ret:YaR s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yq outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y92 s ->evaluate(Y92,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yac hp(n2w(Yav outer))in reached root start YGG z/\evaluate(YGG,z)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YSI s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycya _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yq outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd2U root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yav outer)by exact(YeJo s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YeZy {F} root(start s t:state 64 F)hp log outer ret:YaR s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq outer) ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin n,let next:=Yac hp(n2w(Yav outer))in reached root start YGG z/\evaluate(YGG,z)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbN/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YSI s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIH v(YUt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Y92 b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2R b u(n2w YbN)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbN)in Room.
assert(V:reached root start Y92 b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=Yq outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaR b hp outer)by(exact(Yid s b hp outer Mem D0 B0 Row)).
destruct(YeZx root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb02.
Module Qb03.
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
Import QQ QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab Qaz QaZh QaN QaD QaX QaE QaP Qad Qom QqB Qae Qbb.
Import Qiq QbJ Qdk.
Import alignment.
Import QkQ QcI Qad Qb02 Qau.
Theorem YeZz {F} root(start s t:state 64 F)hp log outer key val ret:YaR s hp outer ->let tab:=Yq outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv n,let next:=Yac hp(n2w(Yav outer))in reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbN/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YSI s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=Yac hp(n2w(Yav outer))).
destruct(YeZy root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)as(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaE journal_increment(Seq Yd2l(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd2l u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yd2l _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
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
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qb03.
Module Qb04.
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
Import Qbf QaD QT Qaar QU QaE Qiq QwT QQ QbJ QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaas Qaxg Qau QcI QZ QKv Qaxl Qaxr Qaxo Qaxk.
Theorem Yea0 {F} root(start s t:state 64 F)hp log n ret outer:let tab:=Yq outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaR s hp outer ->aligned 3 hp ->YlH s log(w2n n)hp outer ->88<=w2n log ->YBA root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlH t log(w2n n+1)(Yac hp(n2w(Yav outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIH v(YUt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Y92 b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2R b u(n2w YbN)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbN)in Room.
assert(V:reached root start Y92 b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlH b log(w2n n)hp outer).
{ unfold YlH,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaR b hp outer)by(exact(Yid s b hp outer Mem Dom Byte Row)).
destruct(YeJp root start b last false YGG hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Bsize:w2n bytes=Yav outer)by exact(YeJo b hp outer bytes Rb Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeJw root start z fin t YGG log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb04.
Module Qb05.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qdg Qiq QaE QZ QaP.
Import QcI Qn8 Qxr Qon QaxC QjI Qfj QOT Qjc Qac Qb03 Qb04 Qaxo Qaxv QKv.
Theorem Yea1 {F}(s t:state 64 F)hp log outer src prior key n ret:let a:=table_arrays_at outer in let bits:=(n2w(Yav outer)*n2w 8)%w in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yq src) ->Yav src=32 ->YhL s(Yq outer)bits(Ygm prior) ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->YlH s log(w2n n)hp outer ->YBA(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaR t top row/\YhL t(Yq row)bits(Ygm(src::prior)) /\YWO t row(src::prior) /\YlH t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yac hp(n2w(Yav outer))).
destruct(YeZz _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjf s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yej,Yj in*;rewrite(Old(Yq outer)88);[exact Empty|left;auto|].
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeI7 en fin next outer src prior key rv(YrJ en hp next outer(YeM s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(YYx s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YHv(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y0r en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top/\Yq r=Yq outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yn in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yn(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YiF fin t top r Frame);exact(YrJ fin stop top r Ready(proj1 Order))|].
split;[change(YhL(Yl t)(Yq r)bits(Ygm(src::prior)));rewrite Frame;exact Own|].
split;[change(YWO(Yl t)r(src::prior));rewrite Frame;exact Index|].
pose proof(Yea0 _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YeK3 next outer top r).
{ destruct Form as[(-> &_)|(ns&ord& -> &_)].
- unfold YeK3;repeat split;intros;auto;lia.
- apply(YeK5 fin next outer top ns ord(YrJ fin stop top _ Ready(proj1 Order)));lia. }
apply(YMK t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeK4 next outer top r k Line)|exact Keys].
Qed.
End Qb05.
Module Qb06.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcI Qon Qdg Qaa QaP Qae QjI Qab QDl QAH QOT Qfj QL3 QKv.
Import QaZ ProtectedGlobal.
Import Qar.
Import QaT.
Import Qa7 Qaxo.
Import Parameters.
Import QGh QAH QDl Qb01 Qb05 Qapi QOT QL3.
Theorem Yea2 {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->Ynr s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yc9(table_arrays_at outer))(table_stride outer)addr(Yav outer)) ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->YlH s log(w2n n)hp outer ->forall next row fresh,Yn t next ->YaR t next row ->Yq row=Yq outer ->Yq fresh=hp ->Yav fresh=32 ->YlH t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(YeZw s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjf s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Re:YaR en top outer)by(exact(YrJ en hp top outer(YeM s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:YlH en log(w2n n)top outer).
{ apply(YMK s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(Y93 hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yj;apply Old;destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yc9(table_arrays_at outer))(table_stride outer)addr(Yav outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold Yej,Yj in*;rewrite(Seg(Yq outer)88);[exact Z|left;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated&Fit' &Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(Yea1 en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap(YJR s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW(YYx s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)as(q&target&Ptr&_&_&Id2&Shape&_&_&Keys).
assert(E:Yn fin next)by(change(Yn(Yl fin)next);rewrite<-Exit;exact Nt).
unfold Yn in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
assert(Ident:target=row)by(exact(Y8q t next next target row(proj1(YiF fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(YlH(Yl t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qb06.
Module Qb07.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae QjI Qab Qag QAH QKv QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QIl.
Import QaT.
Import QGE QaQ Qa7 Qaxo Qazx.
Import Parameters.
Import Qazy QN4 QGh QAH Qazz Qag.
Theorem Yea3 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->forall fresh next,Yq fresh=hp ->YlH t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run fresh next Id.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeZt mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqo s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBA(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YeZs as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeZq en fin rv Me ltac:(exists(n2w YbN);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
change(YlH(Yl t)log(w2n n+1)next fresh);rewrite Exit.
apply(YeZu s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold Yj;change(memory(Yl en)(YhA log i+n2w off)%w=memory s(YhA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(Yn(Yl en)top);rewrite Entry;exact Ptr.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae QjI Qab Qag QAH QL3 QKv QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QIl.
Import QaT.
Import QFJ QGE QaQ Qa7 Qaxt Qaxo Qazx.
Import Parameters.
Import Qazy QN4 QGh QAH Qag Qb07.
Theorem Yea4 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->YYh s tx log(w2n n)hp rows ->forall fresh next,Yq fresh=hp ->w2n hp<=w2n next ->YYh t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r[<-|I].
- split.
+destruct Group as(h&_&_&_&P&_&_&_&Tx&Fence&Msg&Bound&_);pose proof Dir as(_&_&_&_&Hp&_);unfold Yn in Hp,P;rewrite Hp in P;injection P as<-;rewrite Id;lia.
+exact(Yea3 s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order&Keys);split;[exact Order|];destruct Updates as(Sets&Dels).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeZt mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqo s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBA(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YeZs as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeZq en fin rv Me ltac:(exists(n2w YbN);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Inner&_) &_).
destruct(Inner r I)as(_&_&_&Apart).
assert(Dist:Yq outer<>Yq r).
{ intro E;destruct(Apart _ _ _ _(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun(tab k:word 64)=>tab=Yq r ->YZC next r k).
assert(Past:Ytr en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YhA log i)off=Yj s(YhA log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YhA log i+n2w off)%w=memory s(YhA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk&Eq&Region);rewrite Key' in Eq;injection Eq as<-.
destruct Region as(z&B&C' &W&Z&Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:Yn en top)by(change(Yn(Yl en)top);rewrite Entry;exact Ptr).
destruct(YeK0 en fin top log n(Yq outer)rv A Me He ltac:(lia)ltac:(lia)ltac:(rewrite Ge,G by(cbn;tauto);exact J)C N Target ltac:(intro E;contradiction)Past Low U Body)as(_&_&_&_&_&_&After).
change(YlH(Yl t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a&k&v&Tab&Key' &_&Region).
change(Yj fin(YhA log i)0=Word(Yq r))in Target';rewrite Target' in Tab;injection Tab as<-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qb08.
Module Qb09.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae QjI Qab Qag QAH QaE Qm4.
Import QaZ ProtectedGlobal.
Import Qaf QY.
Import QIl.
Import QaT.
Import QGE QaQ Qa7 Qaxt Qaxo Qazx.
Import Parameters.
Import Qazy QN4 QGh QAH Qag Qb00 Qaas.
Theorem Yea5 {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\ Ytr t log(w2n n+1)(YwZ s tx(Yq outer)rows).
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeZt mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqo s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBA(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
pose proof YeZs as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeZq en fin rv Me ltac:(exists(n2w YbN);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yl en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(Yd2k _ _ en fin top log(Yq outer)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Target(reached_root _ _)Body)as(z&last&next&len&R&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YeZv z last false rv n(YJ _ _(proj1 Me)_ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:Ytr en log(w2n n)(YwZ s tx(Yq outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yj en(YhA log i)off=Yj s(YhA log i)off).
{ intros off Size;unfold Yj;change(memory(Yl en)(YhA log i+n2w off)%w=memory s(YhA log i+n2w off)%w);rewrite Entry;apply Old.
destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;auto. }
destruct(YeK0 en fin top log n(Yq outer)rv(YwZ s tx(Yq outer)rows)Me He ltac:(lia)ltac:(lia)Je C N Target(or_intror(or_introl eq_refl))Past Low U Body)as(_&_&_&_&_&_&Out).
change(Ytr(Yl t)log(w2n n+1)(YwZ s tx(Yq outer)rows));rewrite Exit;exact Out.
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
Import QZ QU QN QT QJ QwT Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP QjI Qab QAH QOT Qfj.
Import QaZ ProtectedGlobal.
Import Qar.
Import QaT.
Import Qa7 Qaxo.
Import Parameters.
Import QGh QAH Qb01.
Theorem Yea6 {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->Ynr s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->Yyl s log(w2n n)outer rows ->forall row fresh,Yq row=Yq outer ->Yyl t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(YeZw s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjf s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Pre:Yyl en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->Yj en(YhA log i)off=Yj s(YhA log i)off).
{ intros off Size;unfold Yj;apply Old.
destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _)by lia;exact(Past i Lt). }
pose proof(YeJs en fin top log n(Yq outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key(YrJ en hp top outer(YeM s en hp outer R Dom Byte Seg)ltac:(lia)) (YYx s en hp outer _ _ R Dom Seg Owned)Pre Low Updates Ev)as Done.
change(Yyl(Yl t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(YeHE fin log(w2n n+1)outer rows row(fresh::rows)Done Id).
intros ptr(r&I&E&W);exists r;split;[right;exact I|auto].
Qed.
End Qb0A.
Module Qb0B.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qdg Qiq QaE QaP.
Import QGh QcI Qn8 Qxr Qon QIU Qapi QaxS QaxH.
Theorem Yea7 {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yav outer)*n2w 8)%w in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yq src) ->YaR s hp src ->Yej s(Yq src) ->Yau(YV src)outer ->Yau(fun b n=>b=log/\n=YP)src ->w2n log+YP<=w2n hp ->Yav src=32 ->YhL s(Yq outer)bits(Ygm prior) ->evaluate(YeGJ,s)=(None,t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaR t top row/\YhL t(Yq row)bits(Ygm(src::prior)) /\YWO t row(src::prior) /\ Yav row=Yav outer/\YaR t top src/\Yej t(Yq src) /\ Yau(fun b n=>b=log/\n=YP)row/\Yau(YV row)src/\ (forall peer,YaR s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaR t top peer/\Yau(YV peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeIA s t outer(Yq src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Z|Q];[left;change(Yej(Yl en)(Yq outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeIg s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)as(top&row&P&A&Size&Id&R&O&I&Width&Src&Z&Out&Pair).
destruct(YeII en fin hp log outer key(Yq src)rv(YiF s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Shape&Peers).
assert(Frame:Yl fin=Yl t)by exact(eq_sym Exit).
assert(Top:Yn t stop)by(change(Yn(Yl t)stop);rewrite Exit;exact Hp).
unfold Yn in Top,P;rewrite P in Top;injection Top as<-.
assert(Eq:target=row)by exact(Y8q t top top target row(proj1(YiF fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(YiF s en hp peer Entry Before)Away Disj)as(Done&Sep).
exact(conj(YiF fin t top peer Exit Done)Sep).
Qed.
End Qb0B.
Module Qb0C.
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
Import QbM Qa7 Qau QaL Qbl QaK Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qdg Qiq QaE QZ QaP.
Import QGh QcI Qn8 Qxr Qon QjI Qfj QOT QN4 QaxR QQo Qb0B.
Theorem Yea8 {F}(s t:state 64 F)hp log outer prior key owns peers:let a:=table_arrays_at outer in let bits:=(n2w(Yav outer)*n2w 8)%w in sourceBase<=w2n hp ->aligned 3 hp ->Ydc s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->owns log YP -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->YhL s(Yq outer)bits(Ygm prior) ->evaluate(Yqo,s)=(None,t) ->exists top row src,Yq src=hp/\Yav src=32/\Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaR t top row/\YhL t(Yq row)bits(Ygm(src::prior)) /\YWO t row(src::prior) /\Yav row=Yav outer/\YaR t top src/\Yej t(Yq src) /\ Yau(fun b n=>b=log/\n=YP)row/\Yau(fun b n=>b=log/\n=YP)src/\Yau(YV row)src/\ Ya t(strlit "inner")(Yq src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ (forall peer,YaR s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)outer ->YaR t top peer/\Yau(YV peer)row/\Yau(YV peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yjf s hp outer b n Row Seg);unfold YA in Cell;lia. }
assert(Q:Yej mid(Yq outer) \/YpJ(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Z|Q].
- left;unfold Yej,Yj in*;rewrite(Old(Yq outer)88);[exact Z|left;auto|].
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yau(fun b n=>b=log/\n=YP)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yau(fun b n=>b=log/\n=YP)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIL s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeIf mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yau(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(Yea7 mid t next log outer src prior key(YrJ mid hp next outer(YeM s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width(YYx s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair&Remain).
destruct(Ydi mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaR mid next peer).
{ apply(YrJ mid hp next peer);[|lia];apply(YeM s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(Yjf s hp peer b n Before Seg);unfold YA in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End&SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(Yjf s hp peer b n Before Bs).
pose proof(Ydn mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qb0C.
Module Qb0D.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdg Qiq QaE QaP.
Import QGh QcI Qon QjI QIU QaxG QaxI.
Theorem Yea9 {F}(s t:state 64 F)hp log outer ptr key b n:let a:=table_arrays_at outer in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun c len=>c=log/\len=YP)outer -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yq outer) ->YU b n log YP ->evaluate(YeGJ,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YeIA s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Z|Q];[left;change(Yej(Yl en)(Yq outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeIH en fin hp log outer key ptr rv(YiF s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeIJ s hp outer b n Row Older)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qb0D.
Module Qb0E.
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
Import Qa7 Qau QaL Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdg Qiq QaE QZ QaP.
Import QGh QcI Qon QjI Qfj QOT QN4 Qb0D.
Theorem YeaA {F}(s t:state 64 F)hp log outer key owns peers b n:let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->Ydc s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->owns log YP -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yq outer) ->YU b n log YP ->evaluate(Yqo,s)=(None,t) ->forall x,YA b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YA b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(Yjf s hp outer base len Row Seg);unfold YA in Cell;lia. }
assert(Q:Yej mid(Yq outer) \/YpJ(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Z|Q].
- left;unfold Yej,Yj in*;rewrite(Old(Yq outer)88);[exact Z|left;auto|].
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yau(fun b n=>b=log/\n=YP)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(Yea9 mid t next log outer hp key b n(YrJ mid hp next outer(YeM s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YA in Cell;lia.
Qed.
End Qb0E.
Module Qxw.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau QbM QbC Qa0 QcJ Qar Qfq Qae QBr QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qok Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qey QQ QbC Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ.
Theorem YF7 {F}(s t:state 64 F)bs tx msg fence first hp stop owns:YZ s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YA in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem YeaB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFx s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YFx t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcF s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
apply Write;lia. }
assert(Parts:forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yvq s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YnP s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaC t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydn s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yls s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeD3 s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qxw.
Module Qb0F.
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
Import QZ QU QN QT QJ Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP QjI Qab QDl Qag QAH QeB QKv QaE.
Import QaZ ProtectedGlobal.
Import Qar.
Import QIl.
Import QaT QaK.
Import QFJ QGE QaQ Qa7 Qaxo.
Import Parameters.
Import QGh QAH QDl QaL Qag QaxM Qb06 Qb08 Qb09 Qb0A Qb0C QaxU Qb0E Qyj QeB.
Theorem YeaC {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->Yyl s log(w2n n)outer rows ->YlH s log(w2n n)hp outer ->YYh s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YNN s hp outer addr ->YBA Yqo s log ->evaluate(Yqo,s)=(None,t) ->exists fresh,Yq fresh=hp/\Yav fresh=32/\Ya t(strlit "inner")hp/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\ YQj t tx hp log buf(Yq outer)(fresh::rows)(w2n n+1) /\ Ytr t log(w2n n+1)(YwZ t tx(Yq outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&_);pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YJR s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydc s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yea8 s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)as(top&row&src&Addr&Width&Pt&A&Grow&Id&R&O&I&W&Linked&Empty&Out&Inside&Sep&Name&Locals&Rest).
assert(Keep:forall x,YA tx 72 x ->memory t x=memory s x).
{ exact(YeaA s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (Yqo,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (Yqo,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (Yqo,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:Ynr t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YeIp s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(Yea5 s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt&Room&Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite<-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+exact(Yea6 s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+exact(Yea2 s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+exact(Yea4 s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix&Sl)|[E|(r&Ir&Eq&Size)]].
+left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+right;left;exact E.
+right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qb0F.
Module Qb0G.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qae QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QEc.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QaWZ Qdx QaM QaD Qax QKW Qazy.
Lemma YeaD {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->exists en fin,reached YIO s YeIB en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeIB,en)=(None,fin) /\Yl t=Yl fin.
Proof.
intros M H Fit Run;unfold YIO in Run.
destruct(YRQ _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdU entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaE value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaE YeIB _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybl _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(YsW b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem YeaE {F}(s t:state 64 F)hp row key ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yq row) ->Ya s(strlit "key")key ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->exists en fin rv,reached YIO s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\ Yl t=Yl fin/\mapped en/\Ya en(strlit "t")(Yq row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\ globals en=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(YeaD s t hp ret M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(YeZt u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(QY.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yl en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yl en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qb0G.
Module Qb0H.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdg Qiq QaE QZ QaP.
Import QcI QtC Qon QHA QjI Qfj QOT Qjc Qac QJe Qb03 Qb04 Qaxo Qaxv QKv.
Theorem YeaF {F}(s t:state 64 F)hp log outer key value n ret:let a:=table_arrays_at outer in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->YlH s log(w2n n)hp outer ->YBA(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n(Yac hp(n2w(Yav outer)))<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaR t top row/\YlH t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=Yac hp(n2w(Yav outer))).
destruct(YeZz _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjf s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yej en(Yq outer) \/YpJ(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yej,Yj in*;rewrite(Old(Yq outer)88);[exact Empty|left;auto|].
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaR en next outer)by exact(YrJ en hp next outer(YeM s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YHv(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y0r en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,YeK3 next outer top r/\YaR fin top r).
{ assert(Same:YeK3 next outer top outer)by(unfold YeK3;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(YrJ fin next top outer);[exact(proj2(Yd4H en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(YeIE en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj Same(YrJ fin next top outer Keep More)).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj(YeK5 fin next outer top ns ord Moved More)Moved). }
destruct After as(r&Line&Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(Yn(Yl t)top);rewrite Frame;exact Pt|fold next;lia|exact(YiF fin t top r Frame Ready)|].
pose proof(Yea0 _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
apply(YMK t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeK4 next outer top r k Line)|exact Keys].
Qed.
End Qb0H.
Module Qb0I.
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
Import Qbf QaD QT Qaar QU QaE Qiq QwT QQ QbJ QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaas Qaxg Qau QcI QZ QKv Qaxl Qaxr Qaxo Qaxk.
Theorem YeaG {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yq target in YaR s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaR s hp outer ->aligned 3 hp ->YlH s log(w2n n)hp outer ->88<=w2n log ->YBA root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlH t log(w2n n+1)(Yac hp(n2w(Yav target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIH v(YUt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Y92 b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2R b u(n2w YbN)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbN)in Room.
assert(V:reached root start Y92 b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlH b log(w2n n)hp outer).
{ unfold YlH,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaR b hp outer)by(exact(Yid s b hp outer Mem Dom Byte Row)).
destruct(YeJp root start b last false YGG hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(TargetB:YaR b hp target)by exact(Yid s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=Yav target)by exact(YeJo b hp target bytes TargetB Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeJw root start z fin t YGG log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0I.
Module Qb0J.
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
Import Qa7 Qau Qad QT QU QQ QN Qhi Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdg Qiq QaE QaP.
Import QcI Qon Qaxo QKv QL3 Qb0H Qb0I QFJ QDl Qapi.
Theorem YeaH {F}(s t:state 64 F)hp log outer key value n ret tx rows:let a:=table_arrays_at outer in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer -> (Yej s(Yq outer) \/YpJ(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride outer)key(Yav outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->List.In outer rows ->(forall r,List.In r rows ->YaR s hp r) ->YYh s tx log(w2n n)hp rows ->YBA(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall top row,Yn t top ->YaR t top row ->Yq row=Yq outer ->YYh t tx log(w2n n+1)top(row::YeIk row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order&Keys).
destruct(YeaF s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)as(stop&target&P&A&Grow&Target&R&Done).
unfold Yn in Pt,P;rewrite Pt in P;injection P as<-.
assert(Eq:target=row)by(exact(Y8q t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q[<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply YeIl in Other as(In&Diff);destruct(Hist q In)as(OldOrder&OldKeys);split;[exact OldOrder|].
pose proof(YeaG _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T(Ready q In)Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(YMK t t log(w2n n+1)(w2n n+1)(Yac hp(n2w(Yav outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y93 _ q k top Reg);lia|exact Peer].
Qed.
End Qb0J.
Module Qb0K.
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
Import QZ QU QN QT QJ QwT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcI Qdg Qad Qaa QaP Qae QjI Qab QDl QAH QOT Qfj QL3 QKv QaE.
Import QaZ ProtectedGlobal.
Import Qar QY.
Import QaT.
Import QFJ Qa7 Qaxo.
Import Parameters.
Import QAH QDl QaxM QKW Qb0G Qb0J Qb0H Qb0I.
Theorem YeaI {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->Ynr s tx hp log buf outer rows ->List.In src rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->88<=w2n log ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YNN s hp src addr ->YBA YIO s log ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->YlH s log(w2n n)hp outer ->YYh s tx log(w2n n)hp rows ->forall top row,Yn t top ->YaR t top row ->Yq row=Yq src ->YlH t log(w2n n+1)top outer/\YYh t tx log(w2n n+1)top(row::YeIk row rows).
Proof.
intros M Dir Ix Count Room Low T K Q(Sets&Dels)Run Outer Prior top row Pt Rt Id.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&Rows&_) &_).
destruct(YeaE s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*;pose proof(Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,YaR s hp r ->YaR en h r).
{ intros r Row;apply(YrJ en hp h r);[apply(YeM s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(Yjf s hp r b len Row Seg);unfold YA in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YhA log i)off=Yj s(YhA log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,YlH s log(w2n n)hp r ->YlH en log(w2n n)h r).
{ intros r Past;apply(YMK s en log(w2n n)(w2n n)hp h r r(N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(Y93 hp r k h Reg);lia|exact Past]. }
assert(U:YBA(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src&_&Log&_);assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:YNN en h src addr).
{ destruct Q as[Z|(Alloc&F' &Sep)];[left|right].
- unfold Yej,Yj in*;rewrite Old;[exact Z|].
pose proof(Yjf s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:Yn fin top)by(change(Yn(Yl fin)top);rewrite<-Exit;exact Pt).
assert(Rf:YaR fin top row)by(exact(YiF t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,Yac;apply aligned_align).
destruct(Prior src Ix)as(_&OldSrc).
destruct(YeaF en fin h log src addr hp n rv(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YJR s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N(Move src OldSrc)U Ev)as(stop&updated&Hs&_&More&_).
unfold Yn in Hs;rewrite P in Hs;injection Hs as<-.
change(YlH(Yl t)log(w2n n+1)top outer/\YYh(Yl t)tx log(w2n n+1)top(row::YeIk row rows));rewrite Exit;split.
- pose proof(YeaG _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia)Je C N Tab(Ready outer R)A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(YMK fin fin log(w2n n+1)(w2n n+1)(Yac h(n2w(Yav src)))top outer outer(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(Y93 _ outer k top Reg);lia|exact Other].
- refine(YeaH en fin h log src addr hp n rv tx rows(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YJR s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+intros q I;exact(Ready q(proj1(Rows q I))).
+intros q I;destruct(Prior q I)as(OldOrder&Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qb0K.
Module Qb0L.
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
Import QZ QU QN QT QJ QwT Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad Qaa QaP Qae QjI Qab QAH QOT Qfj QaE Qm4.
Import QaZ ProtectedGlobal.
Import Qaf Qar QY.
Import QIl.
Import QaT.
Import QGE Qa7 Qaxt Qaxo Qazx.
Import Parameters.
Import QAH Qb00 Qaas QKW Qb0G.
Theorem YeaJ {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->Ynr s tx hp log buf outer rows ->List.In src rows ->Yav src=32 ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YBA YIO s log ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->Yyl s log(w2n n)outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\ Yyl t log(w2n n+1)outer rows/\Ytr t log(w2n n+1)(YwZ s tx(Yq outer)rows).
Proof.
intros M Dir Ix Width Count Low T K(Sets&Dels)Run Past Hist.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&_) &Owned).
destruct(YeaE s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*;pose proof(Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:YBA(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(YeZq en fin rv Me ltac:(exists(n2w YbN);split;[exact C|right;reflexivity])Ev)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->Yj en(YhA log i)off=Yj s(YhA log i)off).
{ intros i off Lt Size;unfold Yj;apply Old;destruct(YyS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(Yd2k _ _ en fin h log(Yq src)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Tab(reached_root _ _)Ev)as(z&last&next&len&Rz&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yl fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YeZv z last false rv n(YJ _ _(proj1 Me)_ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+assert(Seg:forall b len a,YV outer b len ->YA b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjf s hp outer _ _ R S);unfold YA in Cell;lia. }
assert(Pre:Yyl en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _)by lia;exact(Past i Lt)).
change(Yyl(Yl t)log(w2n n+1)outer rows);rewrite Exit.
exact(YeJs en fin h log n(Yq src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key(YrJ en hp h outer(YeM s en hp outer R Dom Byte Seg)ltac:(lia)) (YYx s en hp outer _ _ R Dom Seg Owned)Pre Low U Ev).
+set(A:=YwZ s tx(Yq outer)rows).
assert(Pre:Ytr en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab' &Key' &Saved&Allowed);exists a,k,v;rewrite !(Keep _)by lia;auto).
assert(Good:A(Yq src)h)by(right;right;exists src;auto).
destruct(YeK0 en fin h log n(Yq src)rv A Me He ltac:(lia)ltac:(lia)Je C N Tab Good Pre Low U Ev)as(_&_&_&_&_&_&Done).
change(Ytr(Yl t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qb0L.
Module Qb0M.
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
Import Qa7 Qau QaL Qbi Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qdg Qiq QaE QZ QaP.
Import QcI Qn8 Qxr Qon QjI Qfj QOT QKW QIU QaxF QaxH Qapi.
Theorem YeaK {F}(s t:state 64 F)hp log outer inner pre post key ret:let bits:=(n2w(Yav outer)*n2w 8)%w in YaR s hp outer ->YaR s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer ->Yau(fun b n=>b=log/\n=YP)inner ->Yau(YV outer)inner ->mapped s ->Ya s(strlit "inner")(Yq inner) ->Ya s(strlit "key")key -> (Yej s(Yq inner) \/YpJ(Yq inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yc9(table_arrays_at inner))(table_stride inner)key(Yav inner)) ->YhL s(Yq outer)bits(Ygm(List.app pre(inner::post))) ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->exists top updated,Yn t top/\aligned 3 top/\w2n hp+32<=w2n top<=w2n Yy/\YaR t top outer/\ Yq updated=Yq inner/\Yav updated=Yav inner/\YaR t top updated/\ YhL t(Yq outer)bits(Ygm(List.app pre(updated::post))) /\YWO t outer(List.app pre(updated::post)) /\ (forall peer,YaR s hp peer ->Yau(fun b n=>b=log/\n=YP)peer ->Yau(YV peer)inner ->YaR t top peer/\Yau(YV peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(YeIC s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yac hp(n2w 32))in*.
destruct(YeIA u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybj s hp r ->forall b len x,YV r b len ->YA b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)b len x S Cell.
change(memory(Yl en)x=memory s x);rewrite Entry;apply Old;pose proof(YcF s hp _ _ _ _ Rep Base Wide b len S);unfold YA in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaR en next inner)by exact(YrJ en hp next inner(YeM s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yej en(Yq inner) \/YpJ(Yq inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yc9(table_arrays_at inner))(table_stride inner)key(Yav inner)).
{ destruct Q as[Z|Res].
- left;unfold Yej,Yj in*;rewrite(Words inner(proj1 Inner)(Yq inner)88);[exact Z|left;auto|].
pose proof(Yjf s hp inner(Yq inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(YeIG en fin next log outer inner pre post key hp rv(YrJ en hp next outer(YeM s en hp outer Row De Be Keep)ltac:(lia))Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Qe(YYx s en hp outer _ _ Row De Keep Owned)Body)as(top&updated&Pt&A&Grow&R&Id&Width&Done&O&I).
destruct(YeII en fin next log inner key hp rv Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe ltac:(change(mapped(Yl en));rewrite Entry;exact Mu)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Linked&Peers).
unfold Yn in Hp,Pt;rewrite Pt in Hp;injection Hp as<-.
assert(Eq:target=updated)by exact(Y8q fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(Yn(Yl t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n Yy)by lia;refine(conj A(conj Range(conj(YiF fin t top outer Frame R)(conj Id(conj Width(conj(YiF fin t top updated Frame Done)_)))))).
split;[change(YhL(Yl t)(Yq outer)bits(Ygm(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(YWO(Yl t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(YrJ en hp next peer(YeM s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved&ApartUpdated).
exact(conj(YiF fin t top peer Frame Preserved)ApartUpdated).
Qed.
End Qb0M.
Module Qb0N.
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
Import QZ QU QN QT QJ Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP QjI Qab QaxI QDl Qag QAH QeB QKv QaE.
Import QaZ ProtectedGlobal.
Import Qar.
Import QIl.
Import QaT QaK.
Import Qaxw.
Import QFJ QGE Qa7 Qaxo.
Import Parameters.
Import QAH QDl Qag QaxM QaxU Qyj QeB Qb0K Qb0L QKW Qb0M.
Theorem YeaL {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->Ynr s tx hp log buf outer rows ->List.In src rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->Yyl s log(w2n n)outer rows ->YlH s log(w2n n)hp outer ->YYh s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YNN s hp src addr ->YBA YIO s log ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\ YQj t tx hp log buf(Yq outer)rows(w2n n+1) /\ Ytr t log(w2n n+1)(YwZ t tx(Yq outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&Rs&_);destruct(Rs src Ix)as(Src& (Width&_) &Log&Sep).
pose proof(Yjf s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(Yjf s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YJR s hp log src Src Log)as Away.
destruct(YeaJ s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt&Room&Ptr' &Hist').
destruct(List.in_split _ _ Ix)as(pre&post&Split).
destruct(YeaK s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap(YJR s hp log outer Row L)Away Sep M T K Query ltac:(rewrite<-Split;exact Owned)Run)as(top&row&Pt&A&Grow&R&Id&W&Linked&Own&Index&Rest).
assert(Registry:=YeK7 rows src row Ix Id ltac:(congruence)Width).
destruct(YeaI s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter&EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(YeIK s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (YIO,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (YIO,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (YIO,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::YeIk row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+refine(conj _(conj(Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
*rewrite Stable by(cbn;tauto);exact Ts.
*lia.
*lia.
*rewrite Stable by(cbn;tauto);exact J.
*rewrite Stable by(cbn;tauto);exact Cap.
*exact(YeIm s t hp top log buf outer rows src row SD Ix Id ltac:(congruence)R Linked Rest).
*rewrite Split;eapply YeHC;[intros v Prev;exact(YeIo pre src post row v ltac:(congruence)Prev)|exact Own].
+eapply YeHE;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix' &Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qb0N.
Module Qb0O.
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
Import QU QN QT QJ Qax8 Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP QjI Qab QDl QAH QKv QaE.
Import ProtectedGlobal.
Import QaD Qar QY.
Import QIl.
Import QaT.
Import QFJ QGE QaQ Qa7 Qaxo.
Import Parameters.
Import QGh QAH QDl QaL QaxM Qb0C Qb0F Qb0N QG3 QKW.
Theorem YeaM {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:mapped s ->YZ s bs tx msg fence first owns ->Ynr s tx hp log buf outer rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->Yyl s log(w2n n)outer rows ->YlH s log(w2n n)hp outer ->YYh s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YNN s hp outer addr ->Ya s(strlit "key")key ->eval s YEw=Some(ValWord(n2w 1)) ->YBA Yrp s log ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->exists fresh,Yq fresh=hp/\Yav fresh=32/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbN/\ YQj t tx hp log buf(Yq outer)(fresh::rows)(w2n n+2) /\ Ytr t log(w2n n+2)(YwZ t tx(Yq outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Rsel:reached Yrp s YBd s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached Yrp s YIO u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached Yrp s Yqo s).
{ pose proof(branch_run YEw Yqo(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached Yrp s q st ->YBA q st log).
{ destruct Updates as(Sets&Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
destruct(YeaC s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)as(fresh&FId&Width&Name&Nu&Room& (mid&row&srcs&Reg&Grow&Id&Du&Pu&Ku&Iu) &Hu).
assert(Fresh:Ygm srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src&Ix&Addr&Size).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(Yjf s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydc s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YJR s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(Yea8 s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(_&_&created&Created&_&_&_&_&_&_&_&_&_&_&Empty&_&_&_&_&Loc&_).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbN)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:Ytr u log(w2n n+1)(YwZ u tx(Yq row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite<-Next in Actual,Pu,Ku,Iu.
destruct(YeaL u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YI _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)as(Nt&Room2& (stop&out&last&Reg' &More&Id' &D' &P' &K' &I') &Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite<-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qb0O.
Module Qb0P.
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
Import QU QN QT QJ Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qab QAH QKv QaE QaxW.
Import ProtectedGlobal.
Import QaD Qar QY.
Import QIl.
Import QaT.
Import QFJ QGE Qa7 Qaxo.
Import Parameters.
Import QAH QaxM Qb0K QKW QbB Qb0N QG3.
Theorem YeaN {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->Ynr s tx hp log buf outer rows ->List.In src rows ->Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) ->Yyl s log(w2n n)outer rows ->YlH s log(w2n n)hp outer ->YYh s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yq src)]) ->Ya s(strlit "key")addr ->YNN s hp src addr ->YBA Yrp s log ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\ YQj t tx hp log buf(Yq outer)rows(w2n n+1) /\ Ytr t log(w2n n+1)(YwZ t tx(Yq outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q(Sets&Dels)Run.
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(At:reached Yrp s YIO u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:YBA YIO u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[YEw evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq src))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq src))s)in*.
assert(T:Ya u(strlit "inner")(Yq src))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(YeaL u t tx hp log buf outer rows n src addr ret M(YeJ0 s u _ _ _ _ _ _ eq_refl Dir)Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qb0P.
Module QKm.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qae Qab.
Import ProtectedGlobal.
Import QaT.
Import QaQ Qa7.
Import Parameters.
Import Qxw.
Lemma YvA {F}(s t:state 64 F)bs tx msg fence first owns:Yl t=Yl s ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h&_&_&_&H&A&Fit&_).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
apply(YF7 s t bs tx msg fence first h h owns Runtime H);[unfold Yn;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|intros x _;rewrite(f_equal(@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QKm.
Module Qb0Q.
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
Import QU Qbc QaE QaZg QaN QQ QJ Qab QN Qa1 Qae Qad.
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
Import Qbf QaD QT Qaar QU QaE Qiq QQ QbJ QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau QcI.
Import Qaxl Qaj QLx Qaxf Qaxi.
Lemma YeaO {F} root(start s t:state 64 F)hp log n outer x y ret:YaR s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yq outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y00 s ->evaluate(Y00,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yac hp(n2w(Yav outer))in reached root start YMH z/\evaluate(YMH,z)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YSI s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycya _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yq outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye2E root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yav outer)by exact(YeJo s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YeaP {F} root(start s t:state 64 F)hp log outer ret:YaR s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq outer) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists z fin n,let next:=Yac hp(n2w(Yav outer))in reached root start YMH z/\evaluate(YMH,z)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbN/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YSI s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIH v(YUt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeJe root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yl t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaE YeJa Y00 b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeJb b u(n2w YbN)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbN)in Room.
assert(V:reached root start Y00 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=Yq outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaR b hp outer)by(exact(Yid s b hp outer Mem D0 B0 Row)).
destruct(YeaO root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0Q.
Module Qb0R.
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
Import Qbf QaD QT Qaar QU QaE Qiq QQ QbJ QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau QcI Qaf QZ QKv Qaxl Qaxr Qaxo Qaxk Qb0Q Qaxi Qaxf QLx Qb00 Qm4 Qaj.
Theorem YeaQ {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yq target in YaR s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaR s hp outer ->aligned 3 hp ->YlH s log(w2n n)hp outer ->88<=w2n log ->YBA root start log ->mapped start ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN/\YlH t log(w2n n+1)(Yac hp(n2w(Yav target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIH v(YUt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeJe root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yl t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaE YeJa Y00 b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeJb b u(n2w YbN)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbN)in Room.
assert(V:reached root start Y00 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlH b log(w2n n)hp outer).
{ unfold YlH,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaR b hp outer)by(exact(Yid s b hp outer Mem Dom Byte Row)).
destruct(YeJp root start b last true YMH hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Rt:YaR b hp target)by exact(Yid s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=Yav target)by exact(YeJo b hp target bytes Rt Tb Read).
split.
- destruct(YeaO root start b last hp log n target(Word x)(Word y)ret Rt Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room ltac:(pose proof(w2n_lt hp);lia)Tb Old V Tail)as(z' &fin' &Seen&Pub' &Last&Cl' &Az&Sp&Names&_).
rewrite(f_equal(@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(YeZv z' fin' true ret n(YJ _ _(proj1 Mstart)_ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite<-Bsize,n2w_w2n.
exact(YeJw root start z fin t YMH log(w2n n+1)(Yac hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0R.
Module Qb0S.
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
Import QU QaE QaN QQ QJ Qab QN Qae Qad.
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
Import QT QU QaE Qiq QQ QbJ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau QcI Qaf.
Import Qaxl Qaj QLx Qaxf.
Import Qb0Q ProtectedGlobal.
Theorem YeaR {F}(s t:state 64 F)hp log outer ret:YaR s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq outer) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/Yn t(Yac hp(n2w(Yav outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(YeaP _ s s t hp log outer ret Row M H Fit Bound J Cap T(reached_root _ _)Run)as[Same|(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)YMH=true)by(vm_compute;reflexivity).
unfold Yn;rewrite(f_equal(@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(Yac hp(n2w(Yav outer))))).
rewrite(globals_check_sound k _(@YvL F k 16)_ Q z last _(YJ _ _(proj1 M)_ _ Site)Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0S.
Module Qb0T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QaE Qiq Qaxi QLx QQ Qac QgS Qab Qaj Qaf QJ QkQ Qbl QhD QHu QaL QN Qae Qak Qad.
Open Scope N_scope.
Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del") [Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:YMH=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:exists proto,FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma YeaS {F}(s t:state 64 F):evaluate(journal_increment,s)=(None,t) ->exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-;exists x;reflexivity.
Qed.
Import QbW.
Theorem YeaT {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yl t=Yl last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(Yaf false)=FLOOKUP(globals s)(Yaf false) /\ memaddrs en=memaddrs s/\be en=be s/\YSI s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YeJg root start s t hp log ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)Log Cap Visit Run)as[Early|(z&finish&next&Here&Pub&Exit&Al&Span&Names&Domain&Byte&Frame&Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(YaE journal_increment(Seq delete_call(panLang.Return(Const(n2w 0))))z finish ret eq_refl Pub)as(u&Inc&Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(YaE delete_call(panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)as(after&Call&End).
destruct(YeaS z u Inc)as(count& ->).
set(u:=set_global(strlit "journal_n")count z)in*.
assert(NamesU:globals u=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z|+(strlit "journal_n",count)= (globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:Yn u next).
{ unfold Yn;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(YeUp s u bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(Ydi u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)as(body&ls&rt&value&last&Entry&Body&Return&_).
pose proof Entry as(vs&Args&Look&Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto&Decl).
pose proof(YJ _ _(proj1 Map)_ _ AtCall)as Code.
pose proof(Yak u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(At:reached root start(Yh guestFn_htab_del)en)by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:Ya en(strlit "t")tab/\Ya en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end; [injection Look as<- <-;split;reflexivity|discriminate Look]. }
pose proof(Ycr u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(Yj6 _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+intros off Fit;unfold Yj;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
*left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+split.
*intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
*exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(Yaf false)=FLOOKUP(globals s)(Yaf false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem YeaU {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yl t=Yl last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ memaddrs en=memaddrs s/\be en=be s/\YSI s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(YeaT root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Body&End&Live&Table&Operand&Fields&Keep&hp&top&Ptr&Stop&Al&Span&Bs&Ts&_&_&Dom&Byte&Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.
Theorem YeaV {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yl t=Yl last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(YeaU root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Eval&End&Live&Table&Operand&Fields&Keep&_)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qb0T.
Module Qb0U.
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
Import Qa7 Qau QaL Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qiq QaE QaP.
Import QcI Qn8 Qxr QaxC QjI Qfj QOT Qac Qb0T QoL Qaj.
Theorem YeaW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:let bits:=(n2w(Yav outer)*n2w 8)%w in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key -> (forall hp,Yn s hp ->YaR s hp outer) ->YhL s(Yq outer)bits(Ygm prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\YaR t top outer/\ YhL t(Yq outer)bits(Ygm prior) /\YWO t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(YeaT _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Frame&_&Te&Ke&_&_&hp&top&H&Ptr&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;destruct Tables as(hp&xs&ys&zs&H&A&Fit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);specialize(Row hp H).
pose proof(Yid s t hp outer Same D B Row)as R.
pose proof(YYx s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold Yn;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(YeGp t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjf s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeI8 en fin top outer prior rv(YrJ en hp top outer(YeM s en hp outer Row Dom Byte Old)(proj1 Grow)) (YYx s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R&V&Index).
assert(P:Yn fin top)by(unfold Yn;rewrite(QoL.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(Yn(Yl t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(YiF fin t top outer Frame R)_))).
change(YhL(Yl t)(Yq outer)bits(Ygm prior) /\YWO(Yl t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qb0U.
Module Qb0V.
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
Import Qa7 Qau QaL Qad QT QU QQ QN Qhi Qab QaT QJ Qar Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qiq QaE QaP.
Import QcI Qn8 Qxr QjI Qfj QOT Qac Qb0T QoL Qaj Qb0U QDl Qmk.
Theorem YeaX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:let bits:=(n2w(Yav outer)*n2w 8)%w in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->Yn s hp ->YeIj s hp log key outer prior ->YhL s(Yq outer)bits(Ygm prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeIj t top log key outer prior/\ YhL t(Yq outer)bits(Ygm prior) /\YWO t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R&JL&Old&Pair).
destruct(YeaW s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap(YJR s hp log outer R JL)M T K ltac:(intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)as(top&Pt&Al&Fit&Row&Own&Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:w2n hp<=w2n top -> (forall r,List.In r prior ->YaR t top r) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeIj t top log key outer prior/\ YhL t(Yq outer)bits(Ygm prior) /\YWO t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(YeaT _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;unfold Yn in Pt,H;rewrite Names,H in Pt;injection Pt as<-.
apply Finish;[lia|intros r In;exact(Yid s t hp r Same D B(proj1(Old r In)))].
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:Yn t next)by(change(Yn(Yl t)next);rewrite Exit;change(Yn fin next);unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold Yn in Same,Pt;rewrite Pt in Same;injection Same as<-.
assert(Prefix:forall r,YaR s hp r ->w2n log+YP<=w2n(Yq r) ->YaR en top r).
{ intros r Before Low;apply(YrJ en hp top r);[|lia];apply(YeM s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(Yjf s hp r b len Before Seg).
pose proof(YJR s hp log r Before Low log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df&_&Bf&_).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q&_&L&Sep).
apply(YiF fin t top r Exit);apply(YeM en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c&k&Cs&Start&End).
specialize(Sep c k b len Cs Seg);unfold YA in Cell;unfold YU in Sep;lia.
Qed.
End Qb0V.
Module Qb0W.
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
Import Qa7 Qau QaL QT QU QQ QN Qhi Qab QaT QJ Qar Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaE QaP.
Import QcI QjI Qfj QOT Qac Qb0T Qaj QDl Qmk QaxI QAH.
Theorem YeaY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->Ynr s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall x,YA tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
intros x[Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjf s hp outer(Yq outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(YeaT _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaR en next outer).
{ apply(YrJ en hp next outer);[|lia];apply(YeM s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjf s hp outer b len R Seg).
pose proof(YJR s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeIJ s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia].
Qed.
End Qb0W.
Module QT4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdo QZ QT QU Qav Qam QcB Qbo QdX QbJ Qaf Qaq QJ Qab QhK QN Qa9t.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:clear_storage=Dec(strlit "outer")One(Ybb(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.
Local Definition YeaZ(p:prog 64):bool:=match p with DecCall k _ f[Var Local tab;Var Local key] (Seq(If(Cmp asm.Equal _ _) (panLang.Return _)panLang.Skip) (Seq(If(Cmp asm.NotLower _ _)_ _)_))=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key") |_=>false end.
Local Definition Yeaa f:=bool_decide(f=strlit "jdel").
Local Definition Yeab:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition Yeac(xs:list(exp 64)):bool:=match xs with[Var Local tab;Var Local key]=>bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr") |_=>false end.
Definition Yead(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yeaa f|_=>false end.
Local Definition Yeae(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>Yeaa f&&negb(Yeac xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Definition Yeaf(p:prog 64):bool:=match p with Seq a b=>Yead a&&negb(Yead b)|_=>false end.
Local Example delete_parent_checked:forallb(Yrh Yead(fun _=>false))(functions guestAst)=true/\ forallb(YaG(Yij Yead Yeaf)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij Yead Yeaf)(fun _=>true)clear_tail=true/\ Yead clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yeag {F}(en s:state 64 F)site:code en=Yi ->reached clear_tail en site s ->Yead site=true ->exists p,reached clear_tail en p s/\Yeaf p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygd Yead Yeaf(fun _=>false)Decl Parents clear_tail en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yeaf]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Yeaf;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Local Example storage_clear_delete_checked:forallb(Yrh YeaZ Yeaa)(functions guestAst)=true/\ forallb(YaG(Yij YeaZ(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij YeaZ(fun _=>false))(fun _=>true)clear_storage=true/\ YeaZ clear_storage=false/\YeaZ journal_del=true/\ forallb(YaG Yeae clear_callee)(functions guestAst)=true/\ excludes_site Yeae clear_callee clear_storage=true/\ forallb(YaG Yeaf clear_callee)(functions guestAst)=true/\ scoped_slot(strlit "outer")Yeaf clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_del_decl:FLOOKUP Yi(strlit "jdel")=Some( [(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yeah xs:Yeac xs=true ->xs=Yeab.
Proof.
unfold Yeac;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.
Theorem YZf {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en journal_del s ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs en(tx+n2w 32)%w/\Yj en tx 32=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe&NoOther&Pres).
destruct(Ygd YeaZ(fun _=>false)Yeaa Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaS Yeae clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=Yeab).
{ apply Yeah;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];change(negb(Yeac args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:Yead site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(YJ _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Within)];[rewrite<-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(Ybb(strlit "ts")32)=Some ?v|-_=>destruct(YcNi en(strlit "ts")32 v Read)as(holder&tab&G&Access&Cell& ->)end.
rewrite Tx in G;injection G as<-.
destruct(Yeag(set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)as(parent_site&ReachedParent&Parent).
pose proof(YbQi(strlit "outer")Yeaf clear_callee NoOther clear_tail Pres(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:Ya caller(strlit "outer")tab).
{ unfold Ya;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(YfC key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
Theorem Yeai {F}(en s:state 64 F):code en=Yi ->reached clear_storage en journal_del s ->exists site caller,reached clear_storage en site caller/\Yead site=true/\ Yl s=Yl caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygd YeaZ(fun _=>false)Yeaa Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QT4.
Module Qb0X.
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
Import Qa7 Qau QaL QaK QT QU QQ QN Qhi Qab QaT QJ Qar Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawv.
Import lemmas.
Import Qiq QaE QZ QaP.
Import QcI QjI Qfj QOT Qac Qb0T Qaj QDl Qmk QaxI Qb0V QAH Qyj QeB Qag.
Theorem Yeaj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->Ynr s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,w2n hp<=w2n top/\Ynr t tx top log key outer prior/\YWO t outer prior.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
destruct(YeaX s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret Tables Lo Hi J Cap M T K H Dir Owned Run)as(top&Pt&Al&Size&Done&Own&Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjf s hp outer(Yq outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yo by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(YeaT _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaR en next outer).
{ apply(YrJ en hp next outer);[|lia];apply(YeM s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjf s hp outer b len R Seg).
pose proof(YJR s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(Ywu en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeIJ s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yao t tx 32(Yq outer)).
{ split;[rewrite Dom;exact Valid|unfold Yj in*;change(memory t x=panSem.Word(Yq outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf&Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(Yap _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(Yap _ _(proj2 Jf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(Yap _ _(proj2 Cf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QT4.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
End Qb0X.
Module Qb0Y.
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
Import QZ QN QT QJ QwT Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qaa QaP Qab QKv QaE.
Import QaZ ProtectedGlobal.
Import Qar.
Import QIl.
Import QaT.
Import QLV.
Import Qaxu.
Import Qaxv.
Import QFJ QGE Qa7.
Import Parameters.
Theorem Yeak {F}(s t:state 64 F)tx hp top log outer rows count:w2n tx+72<=dimword 64 ->w2n log+YP<=dimword 64 ->count<=YbN ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->YeJM s t tx log ->Ytr s log count(YwZ s tx(Yq outer)rows) ->Yyl s log count outer rows ->YlH s log count hp outer ->YYh s tx log count hp rows ->Ytr t log count(YwZ t tx(Yq outer)rows) /\ Yyl t log count outer rows/\YlH t log count top outer/\YYh t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->Yj t(YhA log i)off=Yj s(YhA log i)off).
{ intros i off Lt Size;destruct(YyS log i ltac:(lia)Fit)as(Pos&End).
unfold Yj;apply Frame;right;unfold YA;rewrite Yo by lia;lia. }
assert(Move:forall r,YeK3 hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab&key&old&T&K&V&Cases).
exists tab,key,old;rewrite !(Word _)by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(YeK2 s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia)Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _)by lia;exact(Ptr i Lt)|split].
+apply(YMK s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(YeK4 hp outer top outer key(Move outer))|exact Keys].
intros i off Lt[->| ->];apply Word;lia.
+refine(YeK6 s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb0Y.
Module Qb0Z.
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
Import QZ QU QN QT QJ Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcI Qad Qaa QaP Qae QjI Qab QAH QKv QaE Qm4.
Import QaZ ProtectedGlobal.
Import Qar.
Import QIl.
Import QaT.
Import QFJ QGE Qa7 Qaxt Qaxo.
Import Parameters.
Import QAH QaL Qb0R Qb0S Qb0W Qb0X Qaxt Qaj Qb0Y.
Theorem Yeal {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:Yam s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->Ynr s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=YbN ->Ytr s log(w2n count)(YwZ s tx(Yq outer)rows) ->Yyl s log(w2n count)outer rows ->YlH s log(w2n count)hp outer ->YYh s tx log(w2n count)hp rows ->88<=w2n log ->YBA(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,Yn t top/\w2n hp<=w2n top/\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbN/\ ((c=count/\top=hp) \/(w2n c=w2n count+1/\top=Yac hp(n2w(Yav outer)))) /\ Ynr t tx top log key outer rows/\Ytr t log(w2n c)(YwZ t tx(Yq outer)rows) /\ Yyl t log(w2n c)outer rows/\YlH t log(w2n c)top outer/\YYh t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(Yeaj s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top&Grow&Dt&Index).
pose proof D as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof Dt as(_&_&_&_&Ht&_).
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+rewrite G;exact C.
+refine(Yeak s t tx hp hp log outer rows(w2n count)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=Yac hp(n2w(Yav outer))).
{ destruct(YeaR s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold Yn in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=Yac hp(n2w(Yav outer)))in*.
assert(Save:forall r,YaR s hp r ->YlH s log(w2n count)hp r ->FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<YbN/\YlH t log(w2n count+1)top r).
{ intros r R Past;destruct(YeaQ _ s s t hp log count ret outer r Row M H Fit ltac:(lia)Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End&Room&Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbN with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=YbN)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+destruct(YeK1 s t hp log count(Yq outer)ret(YwZ s tx(Yq outer)rows)M H Fit ltac:(lia)Log Limit C T(or_intror(or_introl eq_refl))Hist Low Updates Run)as[Bad|(_&_&_&_&_&_&Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab&copied&old&W1&W2&W3&Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite(YeaY s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct(YeJt s t hp log count(Yq outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
*split;[exact Ks|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qb0Z.
Module Qb0a.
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
Import Qa7 Qau QT QN Qhi Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qiq QaP.
Import QcI.
Lemma Yeam {F}(s:state 64 F)hp r b n:YaR s hp r ->YV r b n ->w2n(Yq r)<=w2n b.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb0a.
Module Qb0b.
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
Import QU QaE QaN QQ QJ Qab QN Qae Qad.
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
Import QT QU QaE Qiq QQ QbJ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau Qaf.
Import Qaas Qaxl Qaj Qaxf Qaxi Qb00 Qm4.
Import Qb0Q ProtectedGlobal.
Import Qazx.
Lemma Yean {F}(s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(Yd2k _ s s t hp log tab ret M H Fit Bound J Cap T(reached_root _ _)Run)as(z&fin&top&m&Site&Ev&Exit&Cl&A&Range&Nm&Room&G&_).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YeZv z fin false ret n(YJ _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma Yeao {F}(s t:state 64 F)hp log n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(YeZr s t ret M ltac:(exists(n2w YbN);split;[exact Cap|right;reflexivity])Run)as[Same|(_&m&Nm&Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
destruct(YeJg _ s s t hp log ret M H Fit Bound J Cap(reached_root _ _)Run)as[Same|(z&fin&top&Site&Ev&Exit&A&Range&G&_)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YeZv z fin true ret n(YJ _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qb0b.
Module Qb0c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdo QZ QT QU Qav Qam QcB QdX QbJ Qab Qaf Qaq QJ QN QhK.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Definition Yeap(p:prog 64):bool:=match p with Dec a _ _(Dec b _ _(DecCall c _ f _(Dec _ _ _ _)))=>bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf") |_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition Yeaq:=[Ybb(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition Year(xs:list(exp 64)):bool:=match xs with[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&bool_decide(k=strlit "k")&&bool_decide(v=n2w 1) |_=>false end.
Local Definition Yeas(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(Year xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Example storage_clear_set_checked:forallb(Yrh Yeap is_set)(functions guestAst)=true/\ forallb(YaG(Yij Yeap(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij Yeap(fun _=>false))(fun _=>true)clear_storage=true/\ Yeap clear_storage=false/\Yeap setter=true/\ forallb(YaG Yeas clear_callee)(functions guestAst)=true/\ excludes_site Yeas clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example table_set_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yeat xs:Year xs=true ->xs=Yeaq.
Proof.
unfold Year;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G&Off) &Name) &Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.
Theorem Y2X {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en setter s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs s(tx+n2w 24)%w/\Yj s tx 24=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Ygd Yeap(fun _=>false)is_set Decl Parents clear_storage en s setter Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaS Yeas clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=Yeaq).
{ apply Yeat;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];change(negb(Year args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ybb(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcNi caller(strlit "ts")24 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(YfC key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qb0c.
Module Qb0d.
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
Import Qca Qa7 Qau QT QN Qhi Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q9D QI0 Qeg Qjs Q2q.
Import QAt SiteTracker.
Import Permutation.
Import Qawl.
Import lemmas.
Import Qiq QaP.
Import Qfj Qoq.
Import Qb0X Qb0c Qbf QeP.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
End Qb0d.
Module Qb0e.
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
Import QN QT QJ Qax8 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qae Qab QKv QaE Qm4.
Import ProtectedGlobal.
Import QIl.
Import QaT QaK.
Import QFJ QGE Qaxc QaQ Qa0 Qa7.
Import Parameters.
Import QaL Qcv QaT Qaxc.
Definition Yeau {F}(s:state 64 F)tx hp log outer rows n:=FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=YbN/\ Ytr s log(w2n n)(YwZ s tx(Yq outer)rows) /\Yyl s log(w2n n)outer rows/\ YlH s log(w2n n)hp outer/\YYh s tx log(w2n n)hp rows.
Theorem Yeav {F}(s:state 64 F)bs tx msg fence first owns hp spec r:YZ s bs tx msg fence first owns ->Yn s hp ->List.In spec tx_rows ->Yao s tx(record_offset spec)(Yq r) ->Ybj s hp r ->Yau owns r.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H I Sl Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeJO s tx _ _ spec _ Tr I Sl)as(q&Q&Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ&Apart).
assert(q=r)by exact(Ya8 s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qb0e.
Module Qb0f.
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
Import QT QU QaE Qiq QwT QQ QbJ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxg Qau QcI Qaf Qaxk Qaj QLx.
Import Qaxm Qaxn Qaxo QKv QaP Qaxr Qcr QaS.
Lemma Yeaw {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:let p:=if deleting then YMH else YGG in mapped s ->88<=w2n log ->w2n log+YP<=dimword 64 ->n<=YbN ->YBA root s log ->reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->Yn z before ->w2n before<=w2n Yy ->Yn t after ->YlH z log n before row ->YlH t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:YeJk p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(YeJw root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:YaK(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(YhV p z fin(w2n before)ret(YJ _ _(proj1 M)_ _ Site)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)Floor Run)as(top&Ptr&Grow&_).
unfold Yn in Final;rewrite(f_equal(@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as<-.
intros i I Target;destruct(Keep i I Target)as(key&K&stop&A&B&L&R&Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem Yeax {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaR s hp row ->aligned 3 hp ->YlH s log(w2n n)hp row ->88<=w2n log ->YBA(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlH t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeJq _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys).
exact(Yeaw false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem Yeay {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaR s hp row ->aligned 3 hp ->YlH s log(w2n n)hp row ->88<=w2n log ->YBA(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/YlH t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeJr _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as[Same|(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys)];[left;exact Same|right].
exact(Yeaw true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qb0f.
Module Qb0g.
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
Import QZ QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcI Qaa QaP Qae QjI Qab QAH QKv QaE Qm4.
Import QaZ ProtectedGlobal.
Import Qar.
Import QIl.
Import QaT.
Import QGE Qa7 Qaxt Qaxo.
Import Parameters.
Import QAH Qb0e Qb0f Qb0b Qb0Y Qaj.
Theorem Yeaz {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->Ynr s tx hp log buf outer rows ->Yeau s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->YwZ s tx(Yq outer)rows tab hp ->YBA body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yn t top ->(forall a,YA tx 72 a ->memory t a=memory s a) ->exists c,(c=n \/w2n c=w2n n+1) /\Yeau t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C&Cap&Hist&Ptr&Keys&Inner)T K Good U Run Final Words.
destruct Dir as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof(Yjf s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(Yeak s t tx hp hp log outer rows(w2n n)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap(N.le_refl _)Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbN).
{ destruct deleting;[destruct(Yeao s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C Run);tauto|exact(Yean s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count&Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbN with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:Ytr t log(w2n n+1)(YwZ s tx(Yq outer)rows)).
{ destruct deleting.
- destruct(YeK1 s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p&z&_&_&_&_&Done)];tauto.
- destruct(YeK0 s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p&z&_&_&_&_&Done);exact Done. }
assert(Save:forall r,YaR s hp r ->YlH s log(w2n n)hp r ->YlH t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(Yeay s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(Yeax s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+intros i I;destruct(Tables i I)as(q&copied&old&W1&W2&W3&Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yj;rewrite Words;[exact Word|]. unfold YA;rewrite Yo by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct deleting.
-- destruct(YeJt s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(YeJs s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
*split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qb0g.
Module Qb0h.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qad QaP Qae QjI Qab QMA QAH QaE.
Import ProtectedGlobal.
Import Qar.
Import QaT.
Import Qa7.
Import Parameters.
Import QAH Qiq QMA Qb0a.
Theorem Yeb0 {F}(s t:state 64 F)tx hp next log buf outer rows n:Ynr s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+YP<=w2n tx ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->memaddrs t=memaddrs s ->be t=be s ->YSI s t hp next log ->Ynr t tx next log buf outer rows/\forall a,YA tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_&_&_&_&_&_&_&_& (R&Ord&Rs&_) &_).
assert(Tx:forall a,YA tx 72 a ->memory t a=memory s a)by(intros a[L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(YeIr s t tx hp next log buf outer rows D TxEnd ltac:(unfold Yn;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Al Size ltac:(intros k[<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]Cell;[exact(Tx a Cell)| |].
+pose proof(Yjf s hp outer b len R Seg);pose proof(Yeam s hp outer b len R Seg);unfold YA in Cell;apply Mem;[left;lia|lia].
+destruct(Rs r I)as(Rr&_&Or&_);pose proof(Yjf s hp r b len Rr Seg);pose proof(Yeam s hp r b len Rr Seg);unfold YA in Cell;apply Mem;[left;lia|lia].
Qed.
End Qb0h.
Module QUP.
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
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qab Qbi Qoq QaE.
Import ProtectedGlobal.
Import Qar.
Import QaT.
Import Qa7.
Import Parameters.
Import QaL Qiq.
Lemma Yeb1 {F}(s t:state 64 F)hp next log r:Ybj s hp r ->Yau(fun b n=>b=log/\n=YP)r ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->YSI s t hp next log ->Ybj t next r.
Proof.
intros(Base&W&Wide&Live)Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(Yl6 s t hp next _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(YcF s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End).
pose proof(Apart log YP b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold YA in Cell;unfold YU in Gap;[left;lia|lia].
Qed.
End QUP.
Module Qb0i.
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
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qac Qab QMA QAH QaE QaxW.
Import ProtectedGlobal.
Import QMT Qar.
Import QaT.
Import QGE Qa7 Qaxo.
Import Parameters.
Import QAH QaL Qiq QMA QkQ QMT Qb0b Qb0e Qb0g Qb0h QUP QCj.
Theorem Yeb2 {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YP<=w2n tx ->Ynr s tx hp log buf outer rows ->Yeau s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ya s(strlit "value")val ->YwZ s tx(Yq outer)rows tab hp ->YeJB s tx hp log outer rows ->YBA(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\w2n c=w2n n+1/\Ynr t tx top log buf outer rows/\Yeau t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(YEt _ s s t hp log(Yq r)addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K V(reached_root _ _)Run)as(en&fin&rv&next&old&At&Ev&Exit&Cl&Te&Ke&Ve&Al&Size&Room&G&Dom&Byte&Mem).
destruct(Yeb0 s en tx hp next log buf outer rows(old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybj en next r).
{ refine(Yeb1 s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:Yau(YeIq tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(YeIs en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia)Re Sep Me Te Ke Ve Ev)as(top&Grow&Done).
pose proof(YeJ0 fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YA tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YIa en fin next r addr val rv a Re(proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size)Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(YfH _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(Yeaz false s t tx hp top log buf outer rows n(Yq r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
destruct(Yean s t hp log n(Yq r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit(proj1 Hist)T Run)as(N&Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as<-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbN with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qb0i.
Module Qb0j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq QbC QcJ Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QcD QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ QU QaL Qiq QaE Qbb QbJ QkQ QjZ Qkz QeN QCA Qom.
Import alignment.
Import Qey QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker Qac.
Import Qab QaC QbS QcJ QbC.
Import QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU QR6 QSz QSc QaP QS9 QSC QSr QSp Qxr QaT QTc QDz QOV Quw QTn QIl QGE QTo QjZ QCy QRp Qazu QAx QPQ Qau Qar Qey Qbi QkQ Qiq QrW QaE QvH QaL QQ.
Local Opaque Yi guestAst evaluate.
  Theorem Yeb3 {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydc s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(L++(old++fresh)++warm) /\Yq q<>Yq r/\YV q b len) ->YA b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YEt root start s t hp log(Yq r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdC,Ybz,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcF s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YA c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YP c k Ol Sg)as Sp.
apply Jf;unfold YA,YU in*;lia. }
assert(Gen:Ydc en next owns G).
{ apply(Yls s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]]; [apply Bnd;unfold owns,YS,Yai,YdC,Ybz;left;left;left;split;reflexivity|apply Bnd;unfold owns,YS,Yai,YdC,Ybz;left;right;split;reflexivity|apply Bnd;unfold owns,YS,Yai,YdC,Ybz;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:Yau(fun c k=>c=b/\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,YS,Yai,YdC,Ybz;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,YS,Yai,YdC,Ybz;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,YS,Yai,YdC,Ybz;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(YfH _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Yk7 en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]];[apply Jf;unfold YA in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import QIl QGE Qxr.
Lemma Yeb4 {F}(s:state 64 F)tx log address xs ys count: (forall ptr,Ygm xs ptr ->Ygm ys ptr) ->Ytr s log count(YwZ s tx address xs) ->Ytr s log count(YwZ s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab&k&v&W&K&V&Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
  End Qb0j.
Module Q7W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ QaL QwT Qiq QaE Qbb QbJ QjZ Qkz QeN QCA Qaa Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QaC QPQ QaL QQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSp QaT QTc QDz QOV Quw QTo QjZ QCy QRp Qm4 QSC QRB QSr QTn QAx QUM QIl QGE QFJ Qxr Qar QwT Qaa.
Local Opaque Yi guestAst evaluate.
  Theorem Yeb5 {F}(e:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbN ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQj e tx floor log kbuf address prior(w2n rn) ->Ytr e log(w2n rn)(YwZ e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YeX7 e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->forall w,witer Qm4.journal_guard journal_body e w ->YeXB e w tx floor log kbuf address prior rn/\YeX7 w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(YeXC e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx&Ox&Dx);split;[exact(YeWk x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(YeX3 x y tx log E Ox)|exact(YeX6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(YeXD e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(YeXE e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
  Theorem Yeb6 {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbN ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQj e tx floor log kbuf address prior(w2n rn) ->Ytr e log(w2n rn)(YwZ e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam e bs pl rows n bo arr tx log builder msg fence first ->YuG e tx log ->YuZ e bs pl rows n bo arr tx log builder msg fence first L -> (forall p,Ygm prior p ->exists q,List.In q L/\Yq q=p) ->witer Qm4.journal_guard journal_body e w ->YsM w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(Yeb5 e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(YeXY e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,prior,(List.filter(fun r=>bool_decide(Yav r=32))rws).
assert(Cc:w2n count<=YbN)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(YyS log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YhA log i)off=Yj e(YhA log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YA;rewrite Yo by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in*;rewrite Keep;[exact Gc|left;unfold YA;rewrite Yo by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
  End Q7W.
Module QSU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq QaE Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTo QjZ QCy QRp Qm4 QTn QAx QUM Q7W.
Local Opaque Yi guestAst evaluate.
Lemma Yeb7 {F}(u:state 64 F)args b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")args b ls rt ->b=Yh guestFn_state_restore.
Proof.
intros C(vs&_&Lk&_).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as<- _ _;reflexivity|discriminate Lk].
Qed.
    Import Qbs.
  Theorem Yeb8 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsM y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0&pr0&L0&N0&C0&D0&T0&R&O0).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(YeXl x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QSU.
Module Q77.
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
Import QJ Qab QT Qfx.
Open Scope N_scope.
Import Parameters.
Import Qab QJ QbD Qdu.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
  Lemma Yeb9 f args tag key h:tag=strlit "EvmErr" ->YcQ root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->Yea root start P h ->Yea root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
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
End Q77.
Module QOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpx Qac Qaq QN QT QfK QQN Q77 QbD Qdu Qbf Qaj Qab QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p||ev_store p.
Definition YebA(handler:prog 64->bool)(p:prog 64):bool:=match p with|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont") |panLang.Return _=>true|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&Ye9 handler(YFM finish_allow)h|_=>base_leaf p end.
Definition return_value(dv:exp 64)(offset:N):bool:=match dv with|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty") |Const w=>(offset=?128) &&(w2n w=?0) |_=>false end.
Definition YebB(p:prog 64):bool:=match p with|panLang.Store de dv=>match YjY de with Some k=>return_value dv(w2n k)|None=>false end|_=>false end.
Definition YebC p:=base_leaf p||YebB p.
Example return_finish_checked:Ye9(YebA YebC)(YFM finish_allow)(Yh guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 Yi guestAst evaluate.
Lemma YebD handler p:YebA handler p=true ->base_leaf p=true \/ (exists k e,p=Assign Global k e/\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\tag=strlit "EvmErr" /\f=strlit "create_finish" /\ Ye9 handler(YFM finish_allow)h=true.
Proof.
intros L;destruct p;cbn[YebA]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with|-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag[key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L&C);apply andb_true_iff in L as(T&Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->Yea root start P(Assign Global k e).
Hypothesis store:forall de dv,YebB(panLang.Store de dv)=true ->Yea root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcQ root start P site f args.
Local Lemma YebE p:base_leaf p=true ->Yea root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdA _(Yb2 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.
Local Lemma YebF p:YebC p=true ->Yea root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(YebE p H)|].
destruct p;cbn[YebB]in H;try discriminate H;now apply store.
Qed.
Theorem YebG:Yea root start P(Yh guestFn_finish_child).
Proof.
refine(Yd3Z root start P transfer(YebA YebC)_ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(YebD YebC p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(YebE p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply(Yeb9 root start P framed);[reflexivity| |].
+apply calls;[reflexivity|cbn;split;reflexivity].
+exact(Yd3Z root start P transfer YebC YebF finish_allow calls mapped_start h H).
Qed.
End Effects.
End QOW.
