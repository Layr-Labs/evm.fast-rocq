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
Module QUG.
Import QoN QhY QdB Qeu QeN Qay Qq7 QaP.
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
Import QN QT QJ Qrg Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QSB Qfz QEL QcJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition YeYK {F}(s:state 64 F)(cell:word 64):=exists bo arr idx pl rows n bs,YFx s bo arr idx/\withdrawal_inputs s pl rows n bs/\ YIA s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcW s hp directory parts records zones/\ Y5h s hp bs parts records zones/\ Yw3 directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YD bs)+64<=w2n arr+128/\ YcL parts records zones bs 80/\ YcL parts records zones cell 8/\ YcL parts records zones keybuf 64/\ YcL parts records zones(YD bs)52.
End QUG.
Module Qvs.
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
Import Qcc QUG Qrg Qmf QbY Qae QU QQ QN QT QJ QeV QeB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YeYL {F}(s:state 64 F)bo arr pl rows n bs cell:Ya s(strlit "pl")pl ->YbT s bo arr pl rows n bs cell ->YeYK s cell.
Proof.
intros P(Inputs& (idx&Journal) &Block&Resources).
exists bo,arr,idx,pl,rows,n,bs;exact(conj Journal(conj(conj P Inputs)(conj Block Resources))).
Qed.
Lemma YeYM {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YHO,s)=(None,t) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M Run Catalog;pose proof Catalog as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
change YHO with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
apply(YeAL s(set_global(strlit "bal_index")v s)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;cbn[set_global set_globals globals];now rewrite FLOOKUP_UPDATE) (conj(N.le_refl _)(proj2 Range))eq_refl eq_refl).
- intros a _ _;reflexivity.
- assert(No:~List.In(strlit "bal_index")Yhh)by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
- exact Catalog.
Qed.
End Qvs.
Module QCt.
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
Import Qcc Qq7 QUG Qvs Qrg Qmf QbY Qae QU QQ QN QT QJ QeV QeB Qtz QdB Qab QaA QdG QeW QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeYN {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->evaluate(YrC,s)=(None,t) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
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
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YXW en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(YeAK s(set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H ltac:(unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End QCt.
Module QSh.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai Qa7 Qby QG.
Import QOC Qci QDx Qmz Qar Qu6 ProtectedGlobal Qc7 Qs8 Qac.
Import Qpd QaZO Qix Qaa QZ.
Theorem YeYO {F}(start s t:state 64 F)lower v bo arr idx:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ym9 s ->evaluate(Ym9,s)=(Some(panSem.Return v),t) ->YKf s bo arr idx ->YKf t bo arr idx.
Proof.
intros M B U P Cut At Run(hp&buf&bs&tab&H&Sk&Low&OutGap&Fields&Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ refine(Yli Ycpe start s Ym9 lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base&fp&sp&Ptr&Order).
destruct Ptr as(Heap&Fp&Sp);unfold Yn in H;rewrite H in Heap;injection Heap as<-.
assert(Ptr:YaI s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_&Slot&Floor&Gap&Fit&Sep&Shape).
destruct(YcqC s t hp fp sp v bs Ms Ptr Order ltac:(lia)Run)as(fin&New&Ordered&Grow&_).
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(Yap _ _ Stable(_,s)(proj1 Ms)(eq_refl:keeps_key sk_key Ydx Ym9=true)_ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Ext&Hi) &V);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")Ycw1 Ym9=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+intros j w Member;destruct(V _ _ Member)as(Size&Dm&Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite Yo;[lia|pose proof(w2n_lt hp);lia]).
destruct(YcqC s t hp fp sp v(bo+n2w j)%w Ms Ptr Order Room Run)as(_&_&_&_&Word);unfold Yl;rewrite Word;exact Cell.
- apply(YcuM t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Qs8.Ycuc s t hp bs tab _(conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+exact(Yap _ _(proj1 Qu6.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bs")Ydx Ym9=true)_ _ Run).
+exact Dom.
+exact Byte.
+intros a _ Inside;destruct(YcqC s t hp fp sp v a Ms Ptr Order Inside Run)as(_&_&_&_&Word);exact Word.
Qed.
End QSh.
Module Qiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qmf Qcc Qvs QCt Qpd Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab.
Section Transactions.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition Ylv(s:state 64 F):=YKf s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.
End Transactions.
End Qiz.
Module QHm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qmf Qc4 Qcc Qvs QCt Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qiz Qcq Qas Qe3 QaM.
Local Abbreviation builder:=BuilderKeyBuffer.
Section Run.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylv bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qc4.fresh_tx_call.
Definition YeYP(mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,w2n arr+128<=floor/\w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya3 mid bs pl rows n bo arr tx log(builder keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.
End Run.
End QHm.
Module Qxb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QdG QbY Qrg Qmf Qcc Qvs QCt Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QD9 Qiz Qas QaM QHm.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylv bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeYP bo arr pl rows n bs cells).
Lemma YeYQ(s t:state 64 F):mapped s ->Yj t=Yj s ->inv s ->inv t.
Proof.
intros M E(Out&C);split.
- exact(Ye6C s t bo arr(n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Out).
- intros c H;exact(Yyf s t bo arr pl rows n bs c M E(C c H)).
Qed.
End Stages.
End Qxb.
Module QEm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ QbD QaM Qab.
Open Scope N_scope.
Local Opaque evaluate.
  Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Variables(mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=if mark p then True else match p with|Seq a b=>Yej root start P a/\spine_ok b|Dec _ _ _ b=>spine_ok b|DecCall k sh f args q=>YcR root start P(DecCall k sh f args q)f args/\spine_ok q|_=>True end.
Theorem YeYR u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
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
End QEm.
Module Qaz8.
Import QQl QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import alignment.
Import Qa9 QbU Qg7 QhA Qaa Qbm Qmm QacH QacK QacN Qca Qao Q2s QMu Qace QkG QQl Qacj Qack QUK QZU Qbb Qaic.
Theorem YeYS input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (YZa j/\ j<>64/\ j<>184) ->YgG en(child+n2w j)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZg en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8M input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZh en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YUa en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qaz8.
Module Qaz9.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QbC QcX.
Import alignment.
Import Qa9 Qg7 QhA Qaa Qmm Qca Qao Qlh Q6h QZU Q7l QND QDm QMu Qck QEC Qod QkG Qaz8 QdS Qaic.
Theorem YeYT input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->YnG j ->YgG en(child+n2w j)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:YZa j/\ j<>64/\ j<>184)by(unfold YnG in J;unfold YZa;cbn;intuition lia).
destruct(YeYS input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Safe OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(unfold YnG in J;intuition lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qaz9.
Module QazA.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgy QaX QG.
Import SourceSemantics.
Import QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qg7 QhA Qaa Qmm Qca Qao Qlh QDm QkG QdS QkZ Qaz9 QbE.
Theorem YeYU input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->YgG en(child+n2w 8)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yae en child ->Yae ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Yjs en ended child);[| |exact Buf].
- apply(Yb6g YaM en ended(YdN false rv));[exact(YJ _ _(YJ _ _ Cs _ _ Sys)_ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(YeYT input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp&sp&Fp&Sp&Bound) &Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold YnG in J;rewrite Yo in Bound|- *by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End QazA.
Module QazB.
Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL Qfv QfG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
End QazB.
Module QazC.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QbJ.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qah QbJ QhS Qac Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QbJ Qah Qaw.
Import SourceSemantics Parameters.
Import QaMt.
Import Qzk QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qah QbJ QhS Qac QF5 QxB QZT QWM Qai QaP QaM QBa QSw QaG Qfv Qao QCQ QfG QNs Qsa QaiZ QbE.
Theorem YeYV input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Yjo s child rec.
Proof.
intros D start U P Site Time.
destruct(YdfO input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Yd7l start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YXd op z ret Run)as Tick;pose proof(Y59 start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeV input ctxt s0 k QG.entry_call YfN op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeV input ctxt s0 k QG.entry_call YfN op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZX op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Buf).
destruct S as(Es&_);change(YF(Yj s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
change(Yae(Yj s)ch);now rewrite End.
Qed.
End QazC.
Module QazD.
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
Import Qzk.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QbJ.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qah QbJ QhS Qac Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QbJ Qah Qaw.
Import SourceSemantics Parameters.
Import QaMt.
Import Qzk QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qah QbJ QhS Qac QF5 QxB QZT QWM Qai QaP QaM QBa QSw QaG Qfv Qao QCQ QfG QNs Qsa QaiZ QbE Qem.
Theorem YeYW input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Yjo s child rec/\ Yl s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(YdfO input ctxt s0 k lower s D U P Site Time)as(child&rec&Fr&Low&Gap&S).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Yd7l start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YXd op z ret Run)as Tick;pose proof(Y59 start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeV input ctxt s0 k QG.entry_call YfN op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeV input ctxt s0 k QG.entry_call YfN op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(YdZW op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch&Ret&Active&_&Zero&Buf).
pose proof S as(Es&_);change(YF(Yj s)child)in Es;rewrite End in Es;change(YF z child)in Es.
unfold YF in Es;rewrite Active in Es;injection Es as<-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(Yae(Yj s)ch);now rewrite End.
- change(Yl(Yj s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QbK Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaG Qcn QhD Qcd Qcx QaH QaM QaD.
Lemma YeYX {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->caller_path(YkZ "frame_start")Yce u prepared s ->Ya7 u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YWh s last rec C R Snap)as(G&Keep).
apply(YiI last u ev rec(eq_sym Same)).
assert(W:forall i,i<=232 ->Yl last ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qd7 ProtectedGlobal QQ.
Import Parameters.
Import Qcn QhD Qcd Qcx QaH QaM QaD QazE QdS Qsa Qn6.
Lemma YeYY {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->Yjo s ev rec ->caller_path(YkZ "frame_start")Yce u prepared s ->Yjo u ev rec.
Proof.
intros C Fr Gap(Stack&Buf)Path;split;[exact(YeYX s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev&R&_);destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YWh s last rec C R Snap)as(G&Keep).
apply(Yee last u ev(eq_sym Same));apply(Yjs s last ev);[now rewrite G| |exact Buf].
intros i I;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
unfold YnG in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma YeYZ {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjo s ev rec ->Ykt s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->Yjo t ev rec.
Proof.
intros M Fr Gap(Stack&Buf)Quiet Run;split;[exact(YdAr s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev&Cur&Em&_);exact(YdcX s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ QbK Qaa Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qd7 ProtectedGlobal QQ.
Import Parameters.
Import QfN QhD Qcd Qcx QaH QaM QaD Qem.
Lemma YeYa {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkZ "frame_start")Yce u prepared s ->Yl u ev 32=Yl s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YWh s last rec C Cur Snap)as(G&Keep).
unfold Yl;rewrite<-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YeYb {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Ykt s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl t child 32=Yl s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(Yd8m s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End QazG.
Module QazH.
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
Import Qaj Qab QT QN Qa8 Qau Qaa Qag Qav Qcf QcF QCj QfN Qf6 QqX QdZ QAb Qhy Qca QbK Qd7 QQ QaH Qao QJ.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Example frame_start_ws:forallb(Qag.entry_ok(strlit "ws")Ynv)(functions guestAst) &&Qag.keeps_key(strlit "ws")Ynv(Yh guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YeYc {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(r,t) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yap _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qcf.callees(YoE f))a)acc acc)end.
Definition YeYd:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition YeYe f:=existsb(fun h=>bool_decide(h=f))YeYd.
Example exc_cur_cont:forallb(Qag.entry_ok(strlit "cur_cont")YeYe)(functions guestAst) &&Qag.keeps_key(strlit "cur_cont")YeYe Yns=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qag.entry_ok(strlit "heap_ptr")YeYe)(functions guestAst) &&Qag.keeps_key(strlit "heap_ptr")YeYe Yns=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YeYf {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd9 child ->Ykt s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(YazO _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8k s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(Yie handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8k s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:empty_word st)by(unfold empty_word;rewrite Gst;exact Empty).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall key,Qag.keeps_key key YeYe Yns=true ->forallb(Qag.entry_ok key YeYe)(functions guestAst)=true ->FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(Yap _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+intros a La.
assert(Act:Ycz9 st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:Ye9 child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(YczB st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_&_&Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb&Cb&Hb).
destruct(YLn before last rec ret Cb Tail)as(Gl&Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_&Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yo in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
  Definition YeYg {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\ FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\ memaddrs y=memaddrs x/\be y=be x.
End QazH.
Module QazI.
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
Import QasS Qat Qau QaP QbV Qcz QG QQ QT QN QJ Qaf QY Qab Qac QU Qad Qate Qauo Qaut Q47 Qatd Qaui QeN QdB Qcw QGx Qav4 Qat2 Qeg.
Open Scope N_scope.
Lemma YeYh {F}(en:state 64 F)hp tab key segments records zones cell:YcW en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcM key 20 x ->exists b len,segments b len/\YC b len x) ->YcL segments records zones cell 8 ->Ye8c en(Yja cell(memory en cell)).
Proof.
intros Cat Al(Lo&Hi)K Fit Q Cell.
destruct(Ye8h en hp tab segments records zones Cat)as(H&Name&Base&Ix&Bounds&Resident).
destruct(YeA2 _ _ _ _ _ cell Cell ltac:(unfold YC;lia))as(Covered&Away).
exists hp,tab,key,segments,(YMs records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p&n&Known&Range);specialize(Bounds p n Known);unfold YC in Range;lia.
Qed.
Theorem YeYi {F}(start en b u z:state 64 F)cell hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall x,YcM key 20 x ->exists b len,segments b len/\YC b len x) ->YcL segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=Yja cell(memory u cell)).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5Q)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YPi)by(cbn[QGx.YPi map List.In]in*;tauto).
pose proof(Ye7F f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCj en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCk en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCl en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCm en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(YeYh u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8c x frame)by(intros x Here;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeC1 false)x ->Ye8a x frame)by(intros x Here;apply Ye8d;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCG start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run cell eq_refl).
intros x Here;exact(YeCS cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QazI.
Module QazJ.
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
Import Qat Qae Qau QaP QbV Qcz QG QQ QT QN QJ Qab QU QdB Qav4 Qeg.
Open Scope N_scope.
Import QazI QaQ QIo Qa0 QaT QbC Qas QaK Qd6 Qcy QZ.
Theorem YeYj {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->YzJ u bs pl rows n bo arr tx log buf cell dir floor packet bytes -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybi u h r/\Yl u tx 16=Word(Yq r)) ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
destruct Cat as(h&seg&rec&zones&old&fresh&ix&Ptr&Dir&Block&Rows&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(_&_&Protected&_).
refine(YeYi start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia)_ Protected).
intros key K;destruct(Index key K)as(r&h& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya9 u h hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r In p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YC in*;lia].
Qed.
End QazJ.
Module QVS.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QdN QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qgl Qat Qd6 Qpc QjC Qc8 Qqz QsK QD2 QmQ QCh QaT Qatg QdB QeN Qeu Qau.
Definition YeYk(segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b/\len=n).
Lemma YeYl {F}(s:state 64 F)hp tab size stride segments(records:word 64->Prop)b len:w2n b+len<=w2n tab ->Yov s hp tab size stride segments(fun _ p=>records p) ->Yov s hp tab size stride(YeYk segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->Ywl segments tab stride ks ns ord cap ->Ywl(YeYk segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T&NN&O) &K&KN&_);unfold YoM;repeat split;left;lia. }
destruct Old as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _(proj1(proj1 Ready))Apart)(conj Ready Rest))|].
destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x(or_introl Q)Cell).
Qed.
Theorem YeYm {F}(s:state 64 F)hp directory segments records zones floor b len:YcW s hp directory segments records zones ->Yw3 directory records zones floor ->88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->let more:=YeYk segments b len in YcW s hp directory more records zones/\YcL more records zones b len.
Proof.
intros(H&Name&Base&Bounds&Index&Lists)(Tab&Rs&Zs)Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+split;[exact(YeYl s hp directory 20 24 segments records b len ltac:(lia)Index)|].
refine(Ye8j s s hp hp segments more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
*intros q n Q;exact(proj2(proj2(Bounds q n Q))).
*intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+intros ad R;right;specialize(Rs ad R);lia.
+intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End QVS.
Module QNg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QbF QQ Qbx QbH QaX QG.
Import SourceSemantics.
Import Qac QaT QG.
Local Opaque guestAst Yi.
Import QdW Qb8 QaJ QeW QdG Qab QcZ.
Local Definition YeYn(p:prog 64):=match p with|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "history_storage_address") |_=>false end.
Local Definition YeYo:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route YeYo YeYn YaO YgI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YZD {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YgI s ->exists b ret,reached QG.entry_call start YaO b/\evaluate(YjV,b)=(None,ret) /\ reached YaO b YgI s/\Yj s=Yj ret/\clock s<=clock ret/\ FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(YeW _ _ _ _ _ _ history_invocation_parent(proj1 M)At)as(b&B&Path).
pose proof(YdH _ _ _ _ _ Path)as Whole.
destruct Path as(q&a& [= <-] &E1&q2&b0& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(YjV,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(YCq,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached QG.entry_call start(Seq YCq Yju)b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq YgI YhV)c YgI t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_&Eq)|(Bad&_)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](YJ9[seq_first]YeYn)YaO Yju)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]YaO b Yju c)by(exists Yon,a;split;[reflexivity|split;[exact E1|]];exists(Seq YCq Yju),b0;split;[reflexivity|split;[exact E2|]];exists Yju,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(Ym5 _ _ _ _(strlit "pl")_ _ U eq_refl(proj1(path_mapped _ _ _ _ M B))Pre)as Pl.
pose proof(YCb(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))b0 _ _(proj1(path_mapped _ _ _ _ M AtC))Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(YBD _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End QNg.
Module QWu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QVS QeN QoN QdB QaP Qeu.
Lemma YeYp parts records zones prefix len b bytes:YcL parts records zones b bytes ->YcL(YeYk parts prefix len)records zones b bytes.
Proof.
intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma YeYq {F}(s:state 64 F)hp tab parts records zones floor cell:YcW s hp tab parts records zones ->Yw3 tab records zones floor ->104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->let more:=YeYk parts(n2w 88) (w2n cell+8-88)in YcW s hp tab more records zones/\YcL more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(YeYm s hp tab parts records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia)Limit)as(D&Cover).
set(more:=YeYk parts prefix len)in*.
assert(Cell:YcL more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_&R&Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem YeYr {F}(s:state 64 F)bo arr pl rows n bs pivot cell:YbT s bo arr pl rows n bs pivot ->104<=w2n cell ->w2n cell+8<=w2n arr+128 ->YbT s bo arr pl rows n bs cell.
Proof.
intros(Pay&Journal&Index&hp&tab&parts&records&zones&buf&floor&Dir&Views&Floor&Bound&Key&End&Block&_&Buf&Sk)Low High.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
set(more:=YeYk parts prefix len).
destruct(YeYq s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D&Cell).
assert(V:Y5h s hp bs more records zones).
{ destruct Views as(B&Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply YeYp;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply YeYp;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(YeYp _ _ _ prefix len _ _ Block)(conj Cell(conj(YeYp _ _ _ prefix len _ _ Buf)(YeYp _ _ _ prefix len _ _ Sk)))).
Qed.
End QWu.
Module QazK.
Import Base Classical.
Import words.
Import panSem.
Import QWu QVS QeN Qln Qe3 QIo.
Open Scope N_scope.
Lemma YeYs parts records zones bs tx buf pivot cell:let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=YeYk parts p n in YTE parts records zones bs tx buf pivot ->YcL more records zones cell 8 ->YTE more records zones bs tx buf cell.
Proof.
intros p n more(B&T&_&Buf&Key)Cell;unfold YTE.
exact(conj(YeYp _ _ _ p n _ _ B)(conj(YeYp _ _ _ p n _ _ T)(conj Cell(conj(YeYp _ _ _ p n _ _ Buf)(YeYp _ _ _ p n _ _ Key))))).
Qed.
Theorem YeYt {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:YzJ s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->104<=w2n cell ->w2n cell+8<=floor ->YzJ s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=YeYk parts p n).
destruct(YeYq s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D&Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply YeYp;exact(Sep r Member q k Seg).
- intros q k Seg;apply YeYp;exact(SI q k Seg).
- exact(YeYs _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply YwP;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End QazK.
Module QazL.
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
Import QDs Qau Qa8 Qae Qa0 Qdi QbC QaT Qbl QZ QG QJ Qab QU QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEL.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab QavD QQd Qfy Qawc QaK.
Theorem YeYu {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder msg fence first:code initial=Yi ->reached QG.entry_call initial Ycz x ->List.In(f,body)Yst ->reached Ycz x body u ->Ya u(strlit "addr")addr -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log builder msg fence first ->exists hp r,Yn x hp/\Ybi x hp r/\Yl x tx 16=Word(Yq r) /\ Yau r=20/\Yca 20(YV r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(YeDN initial x u f body addr C Start Target At K)as(item&finish&aw&i&value&Aw&T&I&Call&Frame).
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq x tx _ _ spec Rows Member)as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yl x tx 16=Word(Yq r))in Field;change(Yau r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yj item)=memaddrs(Yj x));now rewrite Frame).
pose proof(YeG2 x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yj item)a=memory(Yj x)a);now rewrite Frame))as Classified.
assert(Name:aw=Yq r)by(pose proof(Captured aw Aw);congruence).
destruct(YblI item finish(Yq r)i _ _ ltac:(now rewrite<-Name)I Classified Call)as[Bad|(key&val&E&Fit&Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End QazL.
Module Q6G.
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
Import Qae Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import QaQ Qa0 QaT QbC Qas QaK Qcy QZ Qfy.
Definition Yn8 {F}(x u:state 64 F)tx:=Yl u tx 16=Yl x tx 16/\forall aw,Yl x tx 16=Word aw ->forall off,List.In off[0;8;32;40;48;80] ->Yl u aw off=Yl x aw off.
Lemma YeYv {F}(x u:state 64 F)bs tx msg fence first owns:Y7 u bs tx msg fence first owns ->Yn8 x u tx ->forall h r,Yn x h ->Ybi x h r ->Yl x tx 16=Word(Yq r) ->Yau r=20 ->exists top,Ybi u top r/\Yl u tx 16=Word(Yq r).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_) (Slot&Fields)h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:Yq q=Yq r)by congruence.
assert(D:YC6 u(Yq r)=YC6 x(Yq r)).
{ unfold YC6,YP0;repeat rewrite(Fields _ Aw)by(cbn;tauto);reflexivity. }
assert(q=r)by(rewrite<-(Yrq u top q Q),Address,D;exact(Yrq x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End Q6G.
Module QazM.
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
Import Qat Qaa Qau QaP QT QJ Qab QeN QdB Qav4 Qeg.
Open Scope N_scope.
Import QIo Qa0 QaT QbC Qas QeN QZ.
Lemma YeYw parts records zones base len cell:YcL parts records zones base len ->YC base len cell ->YcL parts records zones cell 8.
Proof.
intros((q&cap&Known&Lower&Upper) &Recs&Lists)(L&H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold YU in*;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold YU in*;lia.
Qed.
Definition YeYx {F}(s:state 64 F)tx(cell:word 64):=cell=(tx+n2w 16)%w \/exists aw off,Yl s tx 16=Word aw/\List.In off[0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma YeYy {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:YzJ s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->YeYx s tx cell ->YzJ s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads&IX)Field.
destruct Regions as(Bs&Tx&Pivot&Buf&Key).
assert(Slot:forall b len off,YcL parts records zones b len ->off+8<=len ->YcL parts records zones(b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(YeYw _ _ _ b len _ Protected).
destruct Protected as((q&cap&Known&L&E) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known)as(Q&Size&Top).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:YcL parts records zones cell 8).
{ destruct Field as[->|(aw&off&Row&Off& ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq s tx _ _ spec T Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl s tx 16=Word(Yq q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _(Sep q In _ _(or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End QazM.
Module QazN.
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
Import Qat Qau QaP QbV Qcz QG QQ QT QN QJ QY Qab QU Qad QeN QdB Qcw Qav4 Qat2 Qeg.
Open Scope N_scope.
Import QazI QaT Qas QeN QazM Qav5 QQd Qiy.
Theorem YeYz {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcM key 20 a ->exists base len,parts base len/\YC base len a) ->exists top more rs zs,w2n hp<=w2n top<=w2n Yy/\Yp2 hp parts records zones more rs zs/\ YcW z top dir more rs zs/\ forall base len a,YcL parts records zones base len ->YC base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst Yst));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd Y23).
{ change(List.In cmd(map snd Yst));apply in_map_iff;exists(f,cmd);auto. }
destruct(YeCn start en u z cmd hp dir parts records zones rv Body M Base Root(reached_trans _ _ _ _ _ _ Build At)Dir Al(proj2 Bound)ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(YeYi start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand(YeYw parts records zones p len a Region Within)).
Qed.
End QazN.
Module QV3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QkK Qel QD2 QeN Qat QdB Qae QaP QQ QJ Qiy.
Open Scope N_scope.
Theorem YeZ0 {F}(s t:state 64 F)hp top tab parts records zones packet bytes:YcW s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeK s hp tab parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) ->let more:=Yqk parts hp top in YcW t top tab more records zones/\YcL more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(Yp8 s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow))Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_&_&_&Bounds&_&Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q&cap&Known&Lower&Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.
Lemma YeZ1 {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:YcW s hp tab parts records zones ->YcL parts records zones packet bytes ->Yp2 hp parts records zones more rs zs ->YcW t top tab more rs zs ->YcL more rs zs packet bytes/\ forall b len,YeK t top tab more rs zs b len ->YU b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q&cap&Q&L&U);destruct D as(_&_&_&B&_);specialize(B q cap Q).
pose proof(YZt hp _ _ _ _ _ _ _ _ P ltac:(lia)Step)as Next.
split;[exact Next|];destruct Next as(Cover&Rows&Zones);destruct Final as(_&_&_&_&_&Cat).
exact(YCT t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End QV3.
Module Qkx.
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
Import Qe3 Qau Qbh QbG Qa0 QeN QcP QmV Qat Qfw Qae QaK QaT Qa8 QT QJ QZ QaP Qb2 Qel Qbi Qit QdB Qbl QbC Qdi Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QbG Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 Ql5 Qln QIo Qiy QBR.
Definition YVS {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes(extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzW ->Prop):Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdF(YbC bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ Ydd s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)) ->YaD s hp r) /\ (forall r,List.In r(old++fresh) ->YuV segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\ Yau index=28/\w2n arr+128<=w2n(Yq index) /\YaD s hp index/\ Yav(YOg bs tx(old++fresh))index/\Yav(fun b len=>b=buf/\len=64)index/\ YuV segments records zones index/\Yw3 directory records zones floor/\floor<=w2n hp/\ YTE segments records zones bs tx buf cell/\extra hp segments records zones/\ (forall b len,YV index b len ->YU b len packet bytes).
Theorem YeZ2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzW ->Prop):YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall hp parts records zones old fresh,YcW s hp dir parts records zones ->YTE parts records zones bs tx buf cell ->List.Forall2(YaV s tx)tx_rows fresh ->Ydd s hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YuV parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ Yp2 hp parts records zones more rs zs/\ YcW t top dir more rs zs/\ (forall base len a,YcL parts records zones base len ->YC base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YVS t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcL parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcL parts records zones b len ->YcL more rs zs b len).
{ intros b len R;exact(YZt hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaD s hp r ->YuV parts records zones r ->YaD t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply Yly;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YC;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(Ye9e hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition Ym6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun _ parts records zones=>YcL parts records zones packet bytes).
Lemma YeZ3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover&Rows&Zones);destruct Dir as(_&_&_&_&_&Cat).
exact(YCT s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End Qkx.
Module QVG.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit QeG Qab QJ QaK Qae Qad.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 QaQ QaT.
Theorem YAr {F}(s:state 64 F)bs tx msg fence first hp owns:Y7 s bs tx msg fence first owns ->Yn s hp ->exists old fresh warm,List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\List.Forall2(YaV s msg)message_access_rows warm/\ Ydd s hp owns((old++fresh)++warm) /\forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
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
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QVG.
Module QwM.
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
Import Qau Qbh QeN Qat Qfw QaK QaC QaT Qa8 QT QJ QaP Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QJ QaK Qat.
Open Scope N_scope.
Import Qbh QbC Qa8 Qqv Ql5 Qln Qiy QBR QoL.
Definition YBY {F}(s:state 64 F)hp parts records zones msg:=YcL parts records zones msg 176/\ exists warm,List.Forall2(YaV s msg)message_access_rows warm/\ forall r,List.In r warm ->Ybi s hp r/\YuV parts records zones r.
Lemma YeZ4 {F}(s:state 64 F)hp parts records zones msg:YBY s hp parts records zones msg ->forall warm,List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi s hp r) ->forall r,List.In r warm ->YuV parts records zones r.
Proof.
intros(_&ws&W&Group)warm B Ready r I.
assert(ws=warm)by(exact(YhY s hp hp msg _ _ _ W B(fun r J=>proj1(Group r J))Ready));subst warm;exact(proj2(Group r I)).
Qed.
Theorem YeZ5 {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:YcW s hp dir parts records zones ->Yp2 hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YBY s hp parts records zones msg -> (forall b len a,YcL parts records zones b len ->YC b len a ->memory t a=memory s a) ->YBY t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg&warm&Bind&Items)Keep.
assert(Below:forall b len,YcL parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcL parts records zones b len ->YcL more rs zs b len).
{ intros b len R;exact(YZt hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base&W&Wide&Live) &Sep);split.
+split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(fun b len a Seg=>Keep b len a(Sep b len Seg))).
+intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End QwM.
Module QazO.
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
Import Qau Qbh Qa0 QeN Qat Qfw Qae QaK QaC QaT Qa8 QT QJ QaP QaQ Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QJ QaK Qat Qae Qad.
Open Scope N_scope.
Import Qbh Qbl Qa0 Qa8 QaQ Qqv Ql5 Qln QBR QVG.
Theorem YeZ6 {F}(s t:state 64 F)bs tx msg fence first hp stop owns reg parts records zones old fresh:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Ydd s hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuV parts records zones r) ->YcL parts records zones bs 80 ->YcL parts records zones tx 72 ->YcL parts records zones msg 176 -> (forall warm,List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi s hp r) ->forall r,List.In r warm ->YuV parts records zones r) -> (forall b len a,YcL parts records zones b len ->YC b len a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Tables H Top Al Grow BG TG Dom Byte B T Group Sep Bs Tx Msg Heat Keep.
destruct(YAr s bs tx msg fence first hp owns Tables H)as(os&fs&ws&Block&Tr&W&Gr&Recover).
assert(Part:forall r,List.In r(os++fs) ->Ybi s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(Eb:old=os).
{ apply(YhY s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;apply(Recover t stop Top Al Grow BG TG Dom Byte).
intros a[C|[C|[C|(r&b&len&I&Seg&C)]]];[exact(Keep _ _ a Bs C)|exact(Keep _ _ a Tx C)|exact(Keep _ _ a Msg C)|].
apply(Keep b len a);[|exact C];apply in_app_or in I as[A|Hot];[exact(Sep r A b len Seg)|].
exact(Heat ws W(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r Hot b len Seg).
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
Import Qat Qae Qau QaP QbV Qcz QG QQ QT QN QJ Qaf QY Qab QU QeN QdB Qcw Qav4 Qeg.
Open Scope N_scope.
Import QaQ Qa0 Qbh QaT Qas QeN Qbl QaK QQd QazN Qfy QazO Ql5 QaC Qag Qg0 Qaq Qcj Qch QG Qu6 Qa7 Qyo.
Theorem YeZ7 {F}(start en b u z:state 64 F)bs tx msg fence first hp dir parts records zones owns reg old fresh f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Y7 u bs tx msg fence first owns ->YcW u hp dir parts records zones ->sourceBase<=w2n hp ->List.Forall2(YaV u bs)(block_rows++[YaJ])old ->List.Forall2(YaV u tx)tx_rows fresh ->Ydd u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuV parts records zones r) ->YcL parts records zones bs 80 ->YcL parts records zones tx 72 ->YcL parts records zones msg 176 -> (forall warm,List.Forall2(YaV u msg)message_access_rows warm -> (forall r,List.In r warm ->Ybi u hp r) ->forall r,List.In r warm ->YuV parts records zones r) -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcM key 20 a ->exists base len,parts base len/\YC base len a) ->Y7 z bs tx msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Tables Dir Low B T G Sep Bs Tx Msg Heat Operand.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At))as Here.
pose proof(YJ _ _(proj1 M)_ _ Here)as Code.
assert(Safe:Yg5 cmd=true/\keeps_key(strlit "bs")Ydx cmd=true/\keeps_key(strlit "ts")YBj cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;repeat split;reflexivity. }
destruct Safe as(Pure&Block&Tr).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&TxEnd&Fence&After&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YeYz start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(stop&more&rs&zs&Grow&Step&End&Keep).
assert(Range:YgH u).
{ exists hp;split;[exact Ptr|exact(conj Low(conj Max Al))]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(cmd,u)Here Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
pose proof(proj1 End)as Final;unfold Yn in Final;rewrite Final in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YeZ6 u z bs tx msg fence first hp stop owns reg parts records zones old fresh Tables Ptr Final Align Grow(Yap _ _(proj1 block_pointer_after_init)(cmd,u)Code Block _ _ Run) (Yap _ _(proj1 message_transaction_pointer)(cmd,u)Code Tr _ _ Run)Dom Byte B T G Sep Bs Tx Msg Heat Keep).
Qed.
End QazP.
Module Qfr.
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
Import Qat Qae Qau QaP QbV Qcz QG QQ QT QN QJ Qaf QY Qab QU QeN QdB Qcw Qav4 Qeg.
Open Scope N_scope.
Import QaQ QIo Qa0 Qbh QaT QbC Qas QeN QaK Qd6 Qcy QZ Q6G QQd Qkx QV3 QazN Qauu Qfy Qb2 QazL Qag QwM QazP Ql5.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=Y7 s bs tx msg fence first owns/\YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcL parts records zones packet bytes/\YBY s hp parts records zones msg).
Lemma YeZ8 {F}(u:state 64 F)tx hp old fresh reg parts records zones:List.Forall2(YaV u tx)tx_rows fresh ->Ydd u hp reg(old++fresh) -> (forall r,List.In r(old++fresh) ->YuV parts records zones r) -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybi u h r/\Yl u tx 16=Word(Yq r)) ->forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\ forall a,YcM key 20 a ->exists base len,parts base len/\YC base len a.
Proof.
intros Rows Group Sep Index. intros key K;destruct(Index key K)as(r&h0& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybq u tx _ _ spec Rows Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yq q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya9 u h0 hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;split;[exact Fit|intros a W;destruct(Words a W)as(p&l&Piece&C)].
destruct(proj1(Sep r Iq p l Piece))as(q&cap&Known&Lower&Upper);exists q,cap;split;[exact Known|unfold YC in*;lia].
Qed.
Theorem YeZ9 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybi u h r/\Yl u tx 16=Word(Yq r)) ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build At Run Low(Tables&Cat)Index.
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeZ8 u tx hp old fresh reg parts records zones Rows Group Sep Index).
split.
- destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Regions as(Bs&Tr&_).
eapply YeZ7;[exact M|exact Base|exact Root|exact Target|exact Look|exact Build|exact At|exact Run|exact Tables|exact Dir|lia|exact B|exact T|exact G|exact Sep|exact Bs|exact Tr|exact(proj1 Heat)|exact(YeZ4 _ _ _ _ _ _ Heat)|exact(Operand _ _ _ _ _ _ _ T G Sep)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yag false)YeCV cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
eapply YeZ2;[exact Cat|exact Dom|exact Byte|exact(Yap _ _ vector_index_closed(cmd,u)Code Key _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYz start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(YeZ1 u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeZ5 u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
Theorem YeZA {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yn8 x u tx ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M Base Root Target Look Build Scan At Run Low Cat Rx Capture Retained.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
refine(YeZ9 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build Here Run Low Cat _).
intros key K;destruct(YeYu start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&Width&Words).
destruct(YeYv x u bs tx msg fence first owns(proj1 Cat)Retained h r Ptr Row Field Width)as(top&Now&Slot);exists r,top;auto.
Qed.
Theorem Y0v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Y7 s bs tx msg fence first owns/\YzJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|apply YeZ3];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qfr.
Module Q9D.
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
Import Qau QbO Qa0 QeN Qat Qfw Qae QaT Qa8 QQ QT QJ QZ QaP QkK Qel Qbi QaQ Qit QdB Qbl QbC Qdi Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QQ Qab QJ Qat Qae.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 QaQ Qqv Qln QBR Qfr QwM QVG QoL.
Theorem YeZB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YC b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhY s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhY s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YC b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcL parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp8 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCT s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaD s hp r ->(forall b k a,YV r b k ->YC b k a ->memory t a=memory s a) ->YaD t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaD t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydo s hp index b k Ready S);lia. }
assert(HeatT:YBY t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZ4 s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yma s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yly;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YC;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Q9D.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qau Qa0 Qfw QaT Qa8 QT QJ QZ QaP Qbi QaQ Qit QdB QbC Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit Qab QJ.
Open Scope N_scope.
Import Qbi QbC Qa0 Qa8 QaQ Qln QBR.
Definition YeZC {F}(s t:state 64 F)tx(row:record_table):=Yl t tx(record_offset row)=Yl s tx(record_offset row) /\forall tab,Yl s tx(record_offset row)=Word tab ->forall off,List.In off[0;8;32;40;48;80] ->Yl t tab off=Yl s tab off.
Lemma YeZD {F}(s t:state 64 F)tx spec:Yj t=Yj s ->YeZC s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>Yl z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>Yl z tab i)E)]. Qed.
Lemma YeZE {F}(s u t:state 64 F)tx spec:YeZC s u tx spec ->YeZC u t tx spec ->YeZC s t tx spec.
Proof. intros(A&B)(C&D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma YNf spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma YeZF {F}(s t:state 64 F)bs tx msg fence first owns p len spec:List.In spec tx_rows ->Y7 s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeZC s t tx spec.
Proof.
intros Ms;pose proof(YNf spec Ms)as Fit;intros(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&_&_&_&Rows&_&Group&_)Own Size Low Write.
split;[unfold Yl;apply Write;right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(Ybq s tx _ _ spec Rows Ms)as(xs&q&ys&Eq& (_&Field) &Width&Str).
change(Yl s tx(record_offset spec)=Word(Yq q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base&W&Wide&Live) &Apart).
assert(Seg:YV q(Yq q)88)by(left;auto).
pose proof(YcI s hp _ _ _ _ Live Base Wide _ _ Seg)as(_&_&End).
unfold Yl;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End QazQ.
Module QazR.
Import Base.
Import words.
Import panSem.
Import QaT Qau QbC Qcq Qat Qa8 Qaa QZ Qae QazQ Qa0 Qab.
Open Scope N_scope.
Definition YeZG {F}(ref s:state 64 F)tx spec p:=Yl s tx(record_offset spec)=Word p/\ forall a,YC p 88 a ->memory s a=memory ref a.
Lemma YeZH {F}(ref s t:state 64 F)tx spec p:Yj t=Yj s ->YeZG ref s tx spec p ->YeZG ref t tx spec p.
Proof.
intros Same;change(YeZG ref(Yj s)tx spec p ->YeZG ref(Yj t)tx spec p);now rewrite Same.
Qed.
Lemma YeZI {F}(ref s t:state 64 F)tx spec p:List.In spec tx_rows ->w2n tx+72<=dimword 64 -> (forall a,YC tx 72 a \/YC p 88 a ->memory t a=memory s a) ->YeZG ref s tx spec p ->YeZG ref t tx spec p.
Proof.
intros Mem Bound Keep(Slot&Seen);split.
- unfold Yl in*;rewrite Keep;[exact Slot|left;unfold YC].
pose proof(YNf _ Mem);rewrite Yo by lia;lia.
- intros a C;rewrite(Keep a(or_intror C));exact(Seen a C).
Qed.
Lemma YeZJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word p ->w2n tx+72<=w2n hp/\w2n p+88<=w2n hp.
Proof.
intros(h&os&fs&Ptr&_&_&_&TxFit&_&_&Bl&Tr&_&Gr&_)H Mem Slot.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split;[exact TxFit|].
destruct(Ybq s tx _ _ spec Tr Mem)as(xs&q&ys&Eq& (_&Q) &_).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L&_&Wide&Live).
exact(proj2(proj2(YhM s hp _ _ _ _ Live L Wide(Yq q)88(or_introl(conj eq_refl eq_refl))))).
Qed.
End QazR.
Module Q6W.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdj QwB QaE QZ QaL QaT Qa0 Qcq QazR Qaa Qae.
Import ListNotations.
Open Scope N_scope.
Definition YNC {F}(s:state 64 F)tx log address:=w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl s tx 32=Word address/\Yao s address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl s tx off=Word p/\Yep s p.
Theorem YeZK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YNC s tx log address ->YNC t tx log address.
Proof.
intros Group Heap Dom Keep Keys(Addr&Before&Zero&Journal&Cap&Slot&Num&Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(YeZJ s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx&Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->Yl t b off=Yl s b off).
{ intros b off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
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
{ apply(proj2(YeZJ s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold Yep in*;rewrite Cell by lia;exact Root].
Qed.
End Q6W.
Module QazS.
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
Import Qbv QCZ QxA QnS QjV Qd8 Qpl Qul QDX Qgq QaX QaM Qgb Qba Qae Qbs Qb2 QjP QaH QZ QTX QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavI QwB Qag.
Local Example wrapper_result_rollback_globals:forallb(fun k=>forallb(Qag.entry_ok k YdMK)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeZL {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybe s Yk1 post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Yk1,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhd _ _ _ _(proj1 YrZ)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route Ypo YhK s YdR route)in Steps.
destruct(YR1 s route YdR msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQi(strlit "out")YdR ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDd route last packet msg(YJ _ _ C _ _ Visit)Out Arg(Ycz1 route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykr _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(Yzc s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YMQ s route YdR packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YBi key(Reflected key In)s route YdR packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbJ _ _ _ _ Full).
- exact(QTX.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End QazS.
Module QazT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavM QaX QaH Qbv QjV Qas Qbs Qdl QbU Qacc QaC QwH Qvz QZ QU Qab Qac QQ QJ Q6W QazS.
Open Scope N_scope.
Theorem YeZM {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNC s tx log address ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNC en tx log address/\ reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaW en bs tx msg fence first(Yaj owns packet stop) /\ YgD en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaW mid bs tx msg fence first(Yaj owns packet stop) ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW t bs tx msg fence first(Yaj owns packet stop) /\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YeZL s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Yph s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDb s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YcyT s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZK s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaW post bs tx msg fence first(Yaj owns packet stop)).
{ change(YaW(Yj post)bs tx msg fence first(Yaj owns packet stop));rewrite Post;exact Mt. }
pose proof(YBr mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeDn post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaW(Yj t)bs tx msg fence first(Yaj owns packet stop));rewrite Final;exact Lt.
- exact(YBr last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QazT.
Module QazU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcf QcF QwB Qag QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees(rounds:nat)(names:list funname):list funname:=match rounds with|O=>names|S n=>expand_callees n(List.fold_left(fun seen f=>List.fold_left(fun acc g=>if existsb(fun h=>bool_decide(h=g))acc then acc else g::acc) (callees(YoE f))seen)names names)end.
Local Definition YeZN:=Eval vm_compute in expand_callees 12[strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f))YeZN.
Local Lemma YeZO:List.Forall(fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true/\ keeps_key k in_lookup(Yh guestFn_ext_code_of)=true) [journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.
Theorem YeZP {F}(s t:state 64 F)res key:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)YeZO key InK)as(Entries&Body).
exact(Yap _ _ Entries(_,s)C Body _ _ E).
Qed.
Theorem YeZQ {F}(s t:state 64 F)res:code s=Yi ->evaluate(Yh guestFn_ext_code_of,s)=(res,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(YeZP s t res journal_key C E(or_introl eq_refl)). Qed.
End QazU.
Module QazV.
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
Import QJ QG Qab QaM QaX QaE QaP Qau.
Import Qng QaCn ProtectedGlobal Qag QaW.
Definition YeZR(p:prog 64):=negb(YbfD p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition YeZS:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition YeZT:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition YeZU:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma YeZV:forall p,List.In p(YeM YeZR QG.entry_call) ->p=YeZS \/p=YeZT \/p=YeZU.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in(YeM YeZR QG.entry_call)in exact xs) ->p=YeZS \/p=YeZT \/p=YeZU).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition YeZW(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=YbO.
Theorem YeZX {F}(start:state 64 F):code start=Yi ->YeZW(globals start) -> (forall s,reached QG.entry_call start YeZT s ->YeZW(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbO) -> (forall s,reached QG.entry_call start YeZU s ->YeZW(globals s) ->exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->forall p s,reached QG.entry_call start p s ->YeZW(globals s).
Proof.
intros C Init Inc Dec;apply(YbfF[journal_key]YeZW).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZR p=true)by(unfold YeZR;rewrite Simple,Keeps;reflexivity).
destruct(YeZV p(Yc3 YeZR _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+rewrite evaluate_eqn in E;cbn[YeZS evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+destruct(Inc s R Inv)as(n&N&Fit);rewrite evaluate_eqn in E;cbn[YeZT evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(YbO)with 524288 in*;change(dimword 64)with 18446744073709551616;lia.
+destruct(Dec s R Inv)as(n&N&Pos);rewrite evaluate_eqn in E;cbn[YeZU evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m&Q&Fit);rewrite N in Q;injection Q as<-;change(w2n n-1<=YbO);lia.
- exact Init.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab QaM QaX QaE QaP Qau.
Import QaCn ProtectedGlobal Qag QaW.
Import QlG QazV.
Definition cap_key:=strlit "journal_cap".
Definition YeZY(p:prog 64):=negb(YbfD p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition YeZZ:prog 64:=Assign Global cap_key(Const(n2w YbO)).
Example capacity_writer:YeM YeZY QG.entry_call=[YeZZ].
Proof. vm_compute;reflexivity. Qed.
Definition YeZa(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=YbO.
Lemma YeZb {F}(start:state 64 F):code start=Yi ->YeZa(globals start) ->forall p s,reached QG.entry_call start p s ->YeZa(globals s).
Proof.
intros C Seed;apply(YbfF[cap_key]YeZa).
- intros g h H(n&N&Le);exists n;rewrite(H _(or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:YeZY p=true)by(unfold YeZY;rewrite Simple,Keeps;reflexivity).
pose proof(Yc3 YeZY _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[YeZZ evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;try contradiction.
exists(n2w YbO);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem YeZc {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->YeZW(globals t) /\YeZa(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(YbfA _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End QazW.
Module QazX.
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
Import QaP Qa8 Qab Qng.
Import ProtectedGlobal.
Import QaD.
Import QaT.
Import Parameters.
Import Qc4 QcG Qax QaD Qbk.
Definition YeZd {F}(p:prog 64):=forall(s t:state 64 F)rv,evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma YeZe {F} p q:falls_through p=true ->@YeZd F q ->@YeZd F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(YaE p q s t rv Fall E)as(u&_&Run);exact(IH u t rv Run). Qed.
Lemma YeZf {F} x sh f es q:@YeZd F q ->@YeZd F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Rest& ->);exact(IH _ u rv Rest).
Qed.
Lemma YeZg {F}:@YeZd F(Yh guestFn_state_fresh_tx).
Proof.
unfold Yh;cbn[guestFn_state_fresh_tx body].
assert(End:@YeZd F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(YaE(Assign Global journal_key(Const(n2w 0)))_ st fin rv eq_refl E)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply YeZf|apply YeZe;[reflexivity|]].
Qed.
Lemma YeZh {F}(s t:state 64 F):code s=Yi ->evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&rv&fin&En&E&Frame&Loc).
destruct En as(vs&Args&L&Tick).
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact(YeZg _ fin rv E).
Qed.
End QazX.
Module QazY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIp Qe3 Qwt Qwq Qeu Qel QdB Qas Qcq Qay QDH QeF QGh Qj9 QcX QaV Qab QhJ QaY QxO Qcb Qah Qan Qqu Qai QaD QN QT QJ QU QQ QG Qac QY QEU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeZi {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9G block,x)=(None,y) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9G block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeDy x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(ObserveMark x y block Map(conj Tables Catalog)Addr Mark SeenX)). }
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqn _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaE(Y9G true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Yke _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeZj input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9G block,x)=(None,y) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeZi s t addr rv observe Frames ObserveMark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFB input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6C input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeK en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvw en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeD2 input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QazY.
Module QazZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QwH QtL Qfn Qaw QbB QIp Qe3 Qbs QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QaD QN QT QJ QU QQ QG Qac QY QazY Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeZk input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9G block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwS in Run,Site,Witness.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeZj bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Frames ObserveMark(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yke _ _ _ _ End))as Result.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgN b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yac _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDc start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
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
Import QKF QEU Qfn QIp Qe3 QdB Qas Qcq Qay QDH QcX Qab QhJ Qcb Qah Qan Qai QN QT QJ QU QQ QG Qac QY QazZ QqP Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YeZl input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall x y,Yj y=Yj x ->observe x ->observe y) -> (forall x y block,mapped x ->active_catalog x ->Ya x(strlit "addr")addr ->evaluate(Y9G block,x)=(None,y) ->observe x ->observe y) -> (forall x y hp,active_catalog x ->Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) -> (forall x y v,reached Yas out YsY x ->active_catalog x ->evaluate(YsY,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeZk bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeE5 bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(ObserveCode code_entry post v(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yke _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qaza.
Module Qazb.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qhk QbC Qcq Qkv.
Theorem YeZm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ (forall peer p a,List.In peer tx_rows ->Yl s tx(record_offset peer)=Word p ->p<>tab ->YC p 88 a ->memory t a=memory s a) /\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(Ycyu s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds).
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(Ybq s tx _ _ peer Tx Mem)as(xs&q&ys&Eq& (_&Sl) &_).
change(Yl s tx(record_offset peer)=Word(Yq q))in Sl.
rewrite Sl in Cell;injection Cell as<-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite<-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yq q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qazb.
Module Qazc.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qg4 QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import Qazb.
Lemma YeZn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ (forall peer p target a,List.In peer tx_rows ->Yl s tx(record_offset peer)=Word p ->Yl s tx 40=Word target ->p<>target ->YC p 88 a ->memory t a=memory s a) /\ forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YeZm en fin bs pl rows n bo arr tx log builder false row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peers&Words).
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(Yl s tx 40=Word(Yq item))in Field.
rewrite Field in Tar;injection Tar as<-.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(Yl(Yj en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qazc.
Module Qazd.
Import Base.
Import words.
Import panSem pan_commonProps.
Import Qcq Qaxz Qa0 Qbl QZ QaT Qau.
Open Scope N_scope.
Theorem YeZo {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:Ya3 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->Yl s tx(record_offset a)=Word p ->Yl s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Diff Slot Cell.
destruct(YET _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YET _ _ _ j b Tr B)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Theorem YeZp {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:Ya3 s bs pl rows n bo arr tx log builder ->List.In a(block_rows++[YaJ]) ->List.In b tx_rows ->Yl s bs(record_offset a)=Word p ->Yl s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h&os&fs&_&_&_&_&_&_&_&Bl&Tr&Unique&_)A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i&I);destruct(List.In_nth_error _ _ B)as(j&J).
destruct(YET _ _ _ i a Bl I)as(u&U& (_&Su) &_).
destruct(YET _ _ _ j b Tr J)as(v&V& (_&Sv) &_).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs&ys&Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2(map Yq xs)(map Yq(ys++fs))(Yq u)Unique).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End Qazd.
Module Qaze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QauV QhV Qazc Qcq Qac QQ QT QJ QZ Qaa Qa0 Qat Qbb Qay QaT Qau Qazd QazQ Qaxz.
Open Scope N_scope.
Theorem YeZq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->List.nth_error tx_rows i=Some peer ->i<>4%nat ->Yl s tx(record_offset peer)=Word p ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->forall a,YC tx 72 a \/YC p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(YNf _ Member)as Off.
destruct(YeBQ s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&_)|(u&mid&At&Key&Gl&Dom&Byte&Around&Write&Final&_)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Y7a s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h&old&fresh&_&_&_&_&TxFit&_&_&_&Tx&_&Gr&_).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(YET _ _ _ 4%nat codeSpec Tx eq_refl)as(row&AtCode& (_&Mark) &_).
change(Yl s tx 40=Word(Yq row))in Mark.
pose proof(YeZo s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(YET _ _ _ i peer Tx Ix)as(q&AtPeer& (_&Pq) &_).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:YV q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ)buf 64 p 88(active_key_region bs pl rows n bo arr tx log builder)Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->Yl u tx off=Yl s tx off).
{ intros off H;unfold Yl;apply Around;right;rewrite Yo by lia;lia. }
pose proof(YeZn u mid bs pl rows n bo arr tx log builder Mu Gu ltac:(fold buf;pose proof(w2n_lt tx);lia)Key Write)as(_&Peers&Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+rewrite(Records tx 72 a(or_intror(conj eq_refl eq_refl))Rec);apply Around;right;unfold YC in Rec;lia.
+rewrite(Peers peer p(Yq row)a Member(eq_trans(Cell _ Off)Slot) (eq_trans(Cell 40 ltac:(lia))Mark)Ne C).
apply Around;unfold YC in C;unfold YU in Apart;lia.
Qed.
End Qaze.
Module Qazf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDH Qcq Qa0 Qbl QaT QbG Qas Qab QaA QQ QN QT QJ QZ Qau QbC QcP QaL QU Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QIp Qazb Qazd.
Theorem YeZr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf(block:bool)addr i peer p:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->List.nth_error tx_rows i=Some peer ->i<>0%nat ->Yl s tx(record_offset peer)=Word p ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9G block,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ (forall a,YC p 88 a ->memory t a=memory s a) /\ (forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->memory t a=memory s a).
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
- destruct(Ybq s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybq s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YFf kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDg s "bs" bs 72(Yq r)Bs Slot).
- exact(YDg s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YFe kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YFf kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:Yl en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,owns b len/\YC b len a).
{ intros a In;rewrite Width in In.
refine(Yyw bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YeZm en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Headers&Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>Yq r).
{ destruct block.
- intros E;apply(YeZp s bs pl rows n bo arr tx log builder row peer(Yq r)p Group Member InP(proj2 Slot)Peer);symmetry;exact E.
- exact(YeZo s bs pl rows n bo arr tx log builder i 0%nat peer row p(Yq r)Group Ix eq_refl Diff Peer(proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End Qazf.
Module Qazg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKF Qun QEU Qe3 QdB Qas Qcq Qay QDH Qab QxO Qcb Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY QazZ QqP Qaza QazR Qaze Qazf QaT Qau Qa0 QZ Qat Qa8 QhG Qhp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YeZs input ctxt s0 k out s t addr lower rv i spec p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->w2n bs<=w2n tx ->w2n bs<=w2n p ->Yl s tx(record_offset spec)=Word p ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YeZG s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(proj2(YeZl bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>YeZG s x tx spec p)D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(YeZH s x y tx spec p Same).
- intros x y block Map(G&_)A E Seen.
destruct(YeZr x y bs pl rows count bo arr tx log buf block addr i spec p Map G Ix Nr(proj1 Seen)Lo Near A E)as(_&Head&Record).
pose proof G as(h&os&fs&_&_&_&_&TxFit&_).
apply(YeZI s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a[C|C];[exact(Record tx 72 a(or_intror(conj eq_refl eq_refl))C)|exact(Head a C)].
- intros x y hp(G&_)H Keep Seen.
destruct(YeZJ x bs pl rows count bo arr tx log builder hp spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeZI s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a[C|C];apply Keep;unfold YC in C;lia.
- intros x y val Here(G&_)E Seen.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))as Map.
destruct(Yo1 input ctxt s0 k out _ x D Out Here)as(owner&Bs&Sk).
pose proof G as(h&os&fs&_&_&_&_&TxFit&B&_);rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(YeZI s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(YeZq x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia)ltac:(lia)Ix Nc(proj1 Seen)E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here(G&_)Ct E Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Visit)as Root.
destruct(YFB input ctxt s0 k out _ x D Out Visit)as(owner&nib&B&Nib&Nlo).
pose proof G as(h&os&fs&H&_&High&_&_&Bs&_);rewrite Bs in B;injection B as<-.
destruct(YeZJ x bs pl rows count bo arr tx log builder h spec p G H Member(proj1 Seen))as(Tr&Head).
apply(YeZI s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(YkG x y a val(YJ _ _(proj1 M)_ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a/\w2n a+8<=w2n h)by(destruct C as[C|C];unfold YC in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia)Nib ltac:(lia)ltac:(lia)U P E Ct).
Qed.
End ExternalCode.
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
Import SourceSemantics Parameters.
Import QKF QEU Qe3 QdB Qas Qcq Qay QDH Qab Qcb Qan Qai QN QT QJ QU QG QazZ QqP Qaza QaT Qau Qa0 QZ Qat Qa8 Qaa Qazg Qee QeK Qdj QaL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya3 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHL bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YeZt input ctxt s0 k out s t addr lower rv lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl t tx(record_offset spec)=Word p/\Yep t p/\Yao t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(YcRP s tx lo hi tx_rows spec(List.nth_error_In _ _ Ix)Fresh)as(p&stop&After& (Slot&Fit&keys&nodes&ord&half&Lay&_&Empty&_) &End).
destruct(YeZs bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot)Run Time)as(Found&Words).
assert(Word:forall off,off+8<=88 ->Yl t p off=Yl s p off).
{ intros off H;unfold Yl;apply Words;unfold YC;rewrite Yo by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold Yep in*;rewrite Word by lia;exact Empty.
- destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&Zero) &_).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End Qazh.
Module Qazi.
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
Import Qoy QqP QEU Qcc Qe3 Qcq Qas Qai1 QHK QjY Qc4 Qy0 Qfn QavP QavQ QaY Qan Qcb QG QN QT QJ Qaf QQ Qac QY Qai QU Qab Qah Qaw Qun Qa9 Qa7 Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy5:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import QwB QazU QazX Qag Qa7 QZ Qazh Qayu Qee Qdi Qa0 QaE Qez Qdj QaL QaT.
Theorem YeZu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,w2n log+YP<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ (forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl ready tx(record_offset spec)=Word p/\ Yep ready p/\Yao ready p 24(n2w 0)) /\ FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yl5 ready/\ evaluate(Yl5,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yal bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeDv start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yy5,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yy5 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yig _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycup input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y7b start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTB true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeE9 start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeE7 bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeEA input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YeZQ ent post _(proj1 Mm)Call).
exact(YeZh sys mid(YJ _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YTB true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YPK start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeWF start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yap _ _ Fixed(_,sys)(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YeZP ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(Yap _ _ Fixed(_,sys)(YJ _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbO))).
rewrite(YeZP ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(YeZt bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia) (Ybo3 mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yal bs tx)by(unfold Yal;lia).
destruct(YHL bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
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
End Qazi.
Module Qazj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavR QqP Qcc QwH Qcq Qas QaC QEI Qb2 Qa9 Qcb QR6 QLQ QQi QQ5 Qbx QjY QdV QaX Qba QTX QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan Qvz QaL QZ QahV QdW QbH QaiV Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QavS Qazi QazR QaE QwB Qdj Qa0 QaT QazQ Qaa.
Local Example system_constructor_rollback_globals:forallb(fun k=>tail_key_check k 6 YHt Yl5) [journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeZv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first, (exists address,w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl wrapper tx 32=Word address/\Yao wrapper address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl wrapper tx off=Word p/\Yep wrapper p) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgD wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeZu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&LogOrder&Journal&Cap&Headers&Zero&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6H YHt Yl5 YhS ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y3y sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Ycxw input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QTX.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeDT ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDb ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(Ycy1 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXe _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Yctp sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZS start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl wrapper tx(record_offset spec)=Word p/\Yep wrapper p/\Yao wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YeZJ ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yl wrapper p off=Yl ready p off).
{ intros off H;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yl in*;rewrite Keep;[exact Slot|pose proof(YNf spec Mem);rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yep in*;rewrite KeepField by lia;exact Root|split].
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
Import Qdl QbU QavS Qcc QaC Qcq Qas QqK QKv Qnh QDm Qa9 QAw QbV Qbv QaH QfV QcU Qfn Qbe Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV Qvz QaL Qt8 Q6W QazT Qazj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeZw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNC process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ (YaW mid bs tx msg fence first owns ->YgD mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YgD returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeZv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeZM wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBr call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7T wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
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
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qazk.
Module Qazl.
Import Qbs Qae QPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qak Qbv QfB QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QcU QCQ QdR Qj2 Qaf QfG Qeo QY Qah Qai QaH Qf0 Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qnh QxA QaX QZ Qcq QLQ Qa2 Qac QavW Q6W QwB.
Local Definition YeZx:=YeEI++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key YeZx=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbu Qac9 Qmm QacA QaC Qaw Qp4 Qk6 QBa QjP Qfn.
Lemma YeZy input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->Yhv s msg te ->Ya3 s bs pl rows n bo arr tx log builder ->YNC s tx log address ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\Yhv after msg te/\Ya3 after bs pl rows n bo arr tx log builder/\exists hp,YNC after tx log address/\table_heap_frame s after hp hp/\(forall key,List.In key YeZx ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Ydu after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhd _ _ _ _ process_open_site _ _ _ _ _(reached_root Yco s)Run)as(b&z&Path&At&_&E).
destruct(Ysl _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykr _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb YbqP L)as ->.
destruct(YfD v(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQl 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0x _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCv _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y17 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd24 s b msg Path Msg)as(Bm&Mem).
assert(Fb:Yhv b msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
destruct(Yd22 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YXd e mid _ Body)as Spent.
pose proof(Y59 start e(lower+1)M(Yac _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YH2 e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&Hi&_).
pose proof(proj1(Ybq9 e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Yco s root_open b)in Steps.
assert(Keys:forall key,List.In key YeZx ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbN key _(YbK key 10)YfN Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YIS _ _ _ _ _ _ _(YJ _ _ C _ _ Site)Prefix Steps). }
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
split;[exact(Y7T s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(YeZK s after bs pl rows n bo arr tx log builder hp address G H(table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd72 s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd71 input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End Qazl.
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
Import QN QT QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qbv QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QCQ QfG QaH Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QLQ Qa2.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Yco&&call_global_check k(preserves_key k 10)YfN.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbs QasQ QavV QaM.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=Ye5L s bs bo out tab/\YeEH s bs bo out tab.
End Q8i.
Module Qazm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbc Qaj Qdu QbD Qbj Qaq Qac Qaf QfX Qba.
Definition Yqo leaf allow:=Ye8(fun q=>(arithmetic_read_only(arithmetic_reader 5)q||leaf q)%bool)(YF1 allow).
Local Opaque arithmetic_reader arithmetic_read_only Ye8 Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->Yej root start P q.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YeZz p:Yqo leaf allow p=true ->Yej root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yej root start Lift p).
{ refine(YzC root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+apply(Same x t);[exact(YdD _(Yb3 5)q Pure x t r(YJ _ _(proj1 mapped_start)_ _ At)E)|exact L].
+assert(Px:P x)by(apply Get;[exact(YbJ _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D&B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qazm.
Module Qazn.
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
Import QN QT QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qbv QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QCQ QfG QaH Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QLQ Qa2.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Yco&&call_global_check k(preserves_key k 10)YfN.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbs QaM Q8i.
End Qazn.
Module Qazo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import QasO Qeg Qgv Qhx Qgb QaH Qbs Qao.
Import QEC QhA Qow ProtectedGlobal.
Definition Yea0(q:prog 64):=match q with Store a e=>YbRq a e|_=>false end.
Local Opaque YaM evaluate Yi.
End Qazo.
Module Qazp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import QasO Qeg Qgv Qhx Qgb QaH Qao Qow.
Import ProtectedGlobal Qbs.
Import QJ QfG Qfv.
Lemma Yea1 {F}(s:state 64 F):reached YaA s preparation s.
Proof.
assert(Site:reached YaA s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qazp.
Module QWB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QaA QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw9 Qit QaE Qad Qbb QbL QHU QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 QaA Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import QaA Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker Qac.
Import QHU Qab Qau QcN QP6 QaK Qit QQ QaD QQ0 QrE QQE QKX QR8 Qlc Qw9 QKh QDO Qu3 QOm QaP QPq QJw QtM QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QoK QQ1.
Local Opaque Yi guestAst evaluate.
  Theorem Yea2 {F}(s t:state 64 F)r hp key value ret:YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpV(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaS t stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YpY s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeIc s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _))))))); [exact(Yrw t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeX8 t X r hp stop ns ord AX BX Grown).
Qed.
Import QSf QSM Qw9.
  Theorem Yea3 {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YuM s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (exists top z fin,evaluate(YGX,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaS s hp outer ->YlN s log(w2n nj)hp outer ->YlN z log(w2n nj+1)top outer) /\ Yyp s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yyp s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz&Vz)QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeVF s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YGX in Ev.
destruct(YaE(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeXm z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbM _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeWu in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in*.
assert(FrEn:Yj en=Yj(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YuM en tx log).
{ refine(YeXi s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yj en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:Ya en(strlit "value")value)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeXk en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yyp s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yj en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(YeWv _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem Yea4 {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuM s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,Yyp s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeXu root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as(top&z&fin&Site&Ev&Frame&_&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA).
apply(Yea3 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QWB.
Module Qazq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QaK QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QjN QCF QRz QTI QAJ QQ1 Qat Qbs.
Local Opaque Yi guestAst evaluate.
  Definition Yea5 {F}(s:state 64 F)(bs tx msg log a:word 64):=YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/YC log YP a \/exists hp r b len,Yn s hp/\Ybi s hp r/\YV r b len/\YC b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yea5 s bs tx msg log a ->memory t a=memory s a.
  End Foot.
End Qazq.
Module QSD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker QAQ.
Import Qab Qau QaC QcN QP6 QaK QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QjN QCF QRz Qazq QTI QAJ QQ1 Qat Qbs QeG Qbi.
Local Opaque Yi guestAst evaluate.
  Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf:word 64)(r:table_instance):= (exists hp old fresh warm L,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yu9 s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)) \/ (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yl s tx off=Word(Yq r) /\YaS s hp r) \/ (exists hp outer rws,YnB s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
  Definition Yea6 {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf a:word 64):=YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/YC log YP a \/exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r/\YV r b len/\YC b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma Yea7 r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->YC b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Yea8 L:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yu9 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Ydf s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrX s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(Yea7 r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(Yea7 r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzk t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzk t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzk t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
  End WFoot.
End QSD.
Module Qazr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker QAQ.
Import Qab Qau QcN QP6 QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QjN QCF QRz QSD Qazq QTI QAJ QQ1 Qat Qbs.
Local Opaque Yi guestAst evaluate.
  Definition Yea9 {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):= (exists hp off,Yn s hp/\List.In off[16;48;64] /\Yl s tx off=Word(Yq r) /\YaS s hp r) \/ (exists hp outer rws,YnB s tx hp log kbuf outer rws/\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/YC log YP a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,Yea9 s tx log kbuf r ->YV r b len ->YC b len a ->memory t a=memory s a.
  End AFoot.
End Qazr.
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
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ Qbl.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QaC Qbi Qcy QP6 QQ0 Qat QQE QR8 Qbh QKh QPq.
Import QQJ QR2 QbC.
Import QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT Qa0 QTx QOm Qu3 QeG QTH QTI QjN QCF QRz QSg QDO QaK.
Local Opaque Yi guestAst evaluate.
  Theorem YeaA {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydd en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory en x) ->Yq r'=Yq r ->Yau r'=Yau r ->table_stride r'=table_stride r ->Ybi fin stop r' -> (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\ Yu9 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yq q=Yq r ->q=r).
{ intros q I E;exact(Ya9 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcI en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydd fin stop owns others).
{ apply(Yly en fin hp stop owns others(YxQ en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:Ydd fin stop owns(r'::others)).
{ apply(YeXG fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YC bs 80 x \/YC tx 72 x \/YC msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YC b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YC in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaV fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaV fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaV fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeXM r r').
assert(UqO:forall q,List.In q old ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeXM;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeXM;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yg0 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeXP en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeXO fin bs r r' _ old Bo UqO Ea Eb Es)(YeXO fin tx r r' _ fresh To UqF Ea Eb Es)(YeXO fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yq(rp x))Yq(fun q=>YeXN r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydf fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybi fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yzk fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yzk fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yzk fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeXN r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import QAJ Qazr QSD Qat Qau Qae QeG Qbi Qv8.
      Theorem YeaB {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydd en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(inners++items) /\Yq q<>Yq r/\YV q b len) ->YC b len x ->memory fin x=memory en x) ->Yq r'=Yq r ->Yau r'=Yau r ->table_stride r'=table_stride r ->Ybi fin stop r' -> (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\ Yu9 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yq q=Yq r ->q=r).
{ intros q I E;exact(Ya9 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcI en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydd fin stop owns others).
{ apply(Yly en fin hp stop owns others(YxQ en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:Ydd fin stop owns(r'::others)).
{ apply(YeXG fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YC bs 80 x \/YC tx 72 x \/YC msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YC in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaV fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaV fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaV fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeXM r r').
assert(UqO:forall q,List.In q old ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeXM;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeXM;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yg0 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeXP en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeXO fin bs r r' _ old Bo UqO Ea Eb Es)(YeXO fin tx r r' _ fresh To UqF Ea Eb Es)(YeXO fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yq(rp x))Yq(fun q=>YeXN r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydf fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybi fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yzk fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yzk fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yzk fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeXN r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Qazs.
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
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker QAQ.
Import Qab Qau QcN QP6 QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe Qit QSf QSM QSo QaP QTq QSP QSI QSC Qxr QaT QTx QDO QOm Qu3 QTH QjN QCF QRz QSD Qazq QTI QAJ QQ1 Qat Qbs Qazr.
Local Opaque Yi guestAst evaluate.
  Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/YC log YP a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yl s tx off=Word(Yq r) ->YaS s hp r ->YV r b len ->YC b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,Ygu rws ptr<->Ygu prior ptr) ->Yq outer=address ->YnB s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->YV r b len ->YC b len a ->memory t a=memory s a.
  End AFoot3.
End Qazt.
Module Qazu.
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
Import QaP Qae Qj1 Qab Qbi QAQ.
Import QaZ ProtectedGlobal.
Import QaT.
Import QGU Qaxa QaQ Qa0 Qa8.
Lemma YeaC {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->forall tab key,Yw9 s tx(Yq outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds) (_&_&_&_&H&_&_&_& (R&_&Inner&_) &_)tab key Cases;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Cases as[(off&I&Slot)|[->|(src&I& <- &_)]].
- assert(Entry:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec&Isp& <-);destruct(YeJo s tx _ _ spec tab Tr Isp Slot)as(r&Ir& <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base&Width&Wide&Contents).
exact(proj2(proj2(YcI s hp _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl))))).
- exact(Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(Yjm s hp src _ _(proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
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
Import QQ Qaj Qbc QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaM QaD QaX QaE QaP Qw9 Qau.
Import Qng QaCn ProtectedGlobal.
Import QazW Qaao Qaxg Qit Qfn Qo3 Qbc Qaxd Qaj.
Definition YeaD(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w YbO).
Definition YeaE {F}(s:state 64 F):=FLOOKUP(globals s)cap_key=Some(ValWord(n2w YbO)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbO.
Lemma YeaF {F}(s u:state 64 F)(deleting:bool):code s=Yi ->YeaD(globals s) ->evaluate((if deleting then YeK0 else Qw9.journal_guard),s)=(None,u) ->YeaE s.
Proof.
intros C(cap&Cap&Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(YeK1 s u cap C Cap Run))|exact(proj2(Yd2q s u cap C Cap Run))]. }
destruct Live as(n&N&Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma YeaG {F}(s t:state 64 F)rv:mapped s ->YeaD(globals s) ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return rv),t) ->YeaE s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE Qw9.journal_guard Yd2v b last rv eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YeaE;rewrite<-G;exact(YeaF b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
Lemma YeaH {F}(s t:state 64 F)rv:mapped s ->YeaD(globals s) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return rv),t) ->Yx t=Yx s \/YeaE s.
Proof.
intros M Cap Run;pose proof(reached_root(Yh guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeK4 _ _ b last rv Next Body)as[Same|(Visit&Work)].
- left;change(Yx(Yj t)=Yx s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(YaE YeK0 Y1k b last rv eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold YeaE;rewrite<-G;exact(YeaF b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qazv.
Module Qazw.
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
Import Qa8 Qau Qbk QT QU QQ QN Qhl Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QDN.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QIe QOg Qfl Qag.
Lemma YeaI:forallb(entry_ok(strlit "journal_n")YT8)(functions guestAst) &&keeps_key(strlit "journal_n")YT8(YeGV(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeaJ {F}(s t:state 64 F)r value key target query val:mapped s ->Ya s target(Yq r) ->Ya s query key ->Ya s val value ->evaluate(YeIX target query val,s)=(None,t) ->exists en fin rv,reached(YeIX target query val)s(Yh guestFn_jset)en/\Yj en=Yj s/\Yj t=Yj fin/\ Ya en(strlit "t")(Yq r) /\Ya en(strlit "key")key/\Ya en(strlit "value")value/\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin).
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
End Qazw.
Module Qazx.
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaP Qae Qab QAQ QKX QaE.
Import QaZ ProtectedGlobal.
Import QII.
Import QaT.
Import QGU QaQ Qa8 Qazu Qaxr Qaxm.
Theorem YeaK {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->Yq fresh=hp -> (forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->Yl en(YhD log i)off=Yl s(YhD log i)off) ->mapped en ->Yn en alloc ->w2n alloc<=w2n Yy ->w2n log+YP<=w2n alloc ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->Ya en(strlit "t")(Yq outer) ->88<=w2n log ->YBL(Yh guestFn_jset)en log ->evaluate(Yh guestFn_jset,en)=(Some(panSem.Return ret),fin) ->YlN fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun(tab key:word 64)=>tab<>hp).
assert(Good:A(Yq outer)alloc).
{ pose proof(YeaC s bs tx hp log buf outer rows msg fence first owns Group Dir(Yq outer)alloc(or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in*;lia. }
assert(Past:Yty en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key&Saved&Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(YeaC s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(YeKQ en fin alloc log n(Yq outer)ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top&z&Site&Hp&Grow&Al&After).
intros i Lt E;destruct(After i Lt)as(a&k&v&Tab&_&_&Distinct);rewrite E in Tab;injection Tab as<-;exact(False_rect _(Distinct Id)).
Qed.
End Qazx.
Module Qazy.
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
Import QJ Qab QaM QaD QaX QaP Qw9 Qau.
Import Qng QaCn ProtectedGlobal.
Import QazV QKP Qit Qo3 Qaxd.
Definition append_tail(deleting:bool):prog 64:=match(if deleting then YMW else YGX)with Seq _ tail=>tail|_=>Skip end.
Lemma YeaL {F}(s t:state 64 F)(deleting:bool)rv n:code s=Yi ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate((if deleting then YMW else YGX),s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then YMW else YGX)=Seq YeZT(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(YaE YeZT(append_tail deleting)s t rv eq_refl E)as(u&Inc&Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[YeZT evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _(@YuO F journal_key 16)_ Q(set_global journal_key(ValWord(n+n2w 1)%w)s)t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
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
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad QaP Qae Qj1 Qab Qag QAQ QaE.
Import ProtectedGlobal.
Import QY.
Import QaT.
Import Qa8 Qaxm Qazv.
Import Parameters.
Import Qazw QOg QF7 QAQ Qag.
Theorem YeaM {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnB s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->exists en fin top rv,mapped en/\reached Yqs s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\ Yn en top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbO/\ Ya en(strlit "t")(Yq outer) /\Ya en(strlit "key")addr/\Ya en(strlit "value")hp/\ YBL(Yh guestFn_jset)en log/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeaJ mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqs s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBL(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof YeaI as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeaG en fin rv Me ltac:(exists(n2w YbO);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _(conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(Yj en)=memaddrs s/\be(Yj en)=be s/\forall x,w2n x+8<=w2n hp ->memory(Yj en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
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
Import QU Qbe QaE QaZc Qaaj Qw9 QaM QQ QJ Qab QN Qa1 Qae Qad.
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
Import Qbc QaD QT Qaan QU QaE Qit Qw9 QQ QbL QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau QcN.
Import Qaao Qaxj.
Lemma YeaN {F} root(start s t:state 64 F)hp log n outer x y ret:YaS s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yq outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Yd2v s ->evaluate(Yd2v,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yab hp(n2w(Yau outer))in reached root start YGX z/\evaluate(YGX,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YSZ s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YC9 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycyz _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yq outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Yd2t root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yau outer)by exact(YeKE s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YeaO {F} root(start s t:state 64 F)hp log outer ret:YaS s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")(Yq outer) ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists z fin n,let next:=Yab hp(n2w(Yau outer))in reached root start YGX z/\evaluate(YGX,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbO/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YSZ s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Yd2v b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2q b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbO)in Room.
assert(V:reached root start Yd2v b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=Yq outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaS b hp outer)by(exact(Yij s b hp outer Mem D0 B0 Row)).
destruct(YeaN root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb00.
Module Qb01.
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
Import QJ Qab QaA QaZd QaM QaD QaX QaE QaP Qad Qo3 Qrl Qae Qbb.
Import Qit QbL Qdm.
Import alignment.
Import QkY QcN Qad Qb00 Qau.
Theorem YeaP {F} root(start s t:state 64 F)hp log outer key val ret:YaS s hp outer ->let tab:=Yq outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv n,let next:=Yab hp(n2w(Yau outer))in reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbO/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YSZ s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YeaO root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)as(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
destruct(YaE journal_increment(Seq Yd3B(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3B u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yd3B _ u last ret eq_refl Tail)as(after&Call&End).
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
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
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
Import Qbc QaD QT Qaan QU QaE Qit Qw9 QQ QbL QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaao Qaxe Qau QcN QZ QKX Qaxj Qaxp Qaxm Qaxi.
Theorem YeaQ {F} root(start s t:state 64 F)hp log n ret outer:let tab:=Yq outer in mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaS s hp outer ->aligned 3 hp ->YlN s log(w2n n)hp outer ->88<=w2n log ->YBL root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlN t log(w2n n+1)(Yab hp(n2w(Yau outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Yd2v b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2q b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Yd2v b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlN b log(w2n n)hp outer).
{ unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaS b hp outer)by(exact(Yij s b hp outer Mem Dom Byte Row)).
destruct(YeKF root start b last false YGX hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Bsize:w2n bytes=Yau outer)by exact(YeKE b hp outer bytes Rb Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeKM root start z fin t YGX log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb02.
Module Qb03.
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QcN Qor Qxr QoK QaxA Qj1 Qfk QN0 Qjq Qac Qb01 Qb02 Qaxm Qaxt QKX.
Theorem YeaR {F}(s t:state 64 F)hp log outer src prior key n ret:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yq src) ->Yau src=32 ->YhN s(Yq outer)bits(Ygu prior) ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->YlN s log(w2n n)hp outer ->YBL(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaS t top row/\YhN t(Yq row)bits(Ygu(src::prior)) /\YW6 t row(src::prior) /\YlN t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YeaP _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YC b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjm s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yep en(Yq outer) \/YpV(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yep,Yl in*;rewrite(Old(Yq outer)88);[exact Empty|left;auto|].
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YeIV en fin next outer src prior key rv(YrR en hp next outer(YeU s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(YYJ s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YHF(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y0L en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top/\Yq r=Yq outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yn in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(YiL fin t top r Frame);exact(YrR fin stop top r Ready(proj1 Order))|].
split;[change(YhN(Yj t)(Yq r)bits(Ygu(src::prior)));rewrite Frame;exact Own|].
split;[change(YW6(Yj t)r(src::prior));rewrite Frame;exact Index|].
pose proof(YeaQ _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YeKT next outer top r).
{ destruct Form as[(-> &_)|(ns&ord& -> &_)].
- unfold YeKT;repeat split;intros;auto;lia.
- apply(YeKV fin next outer top ns ord(YrR fin stop top _ Ready(proj1 Order)));lia. }
apply(YM1 t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeKU next outer top r k Line)|exact Keys].
Qed.
End Qb03.
Module Qb04.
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcN QoK Qdj Qaa QaP Qae Qj1 Qab QDe QAQ QN0 Qfk QMq QKX.
Import QaZ ProtectedGlobal.
Import Qat.
Import QaT.
Import Qa8 Qaxm.
Import Parameters.
Import QF7 QAQ QDe Qazz Qb03 Qapf QN0 QMq.
Theorem YeaS {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnB s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yc5(table_arrays_at outer))(table_stride outer)addr(Yau outer)) ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->YlN s log(w2n n)hp outer ->forall next row fresh,Yn t next ->YaS t next row ->Yq row=Yq outer ->Yq fresh=hp ->Yau fresh=32 ->YlN t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(YeaM s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YC b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjm s hp outer _ _ R S);unfold YC in Cell;lia. }
assert(Re:YaS en top outer)by(exact(YrR en hp top outer(YeU s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:YlN en log(w2n n)top outer).
{ apply(YM1 s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(YeJN hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yl;apply Old;destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:Yep en(Yq outer) \/YpV(Yq outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(Yc5(table_arrays_at outer))(table_stride outer)addr(Yau outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold Yep,Yl in*;rewrite(Seg(Yq outer)88);[exact Z|left;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated&Fit' &Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YeaR en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap(YJ3 s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW(YYJ s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)as(q&target&Ptr&_&_&Id2&Shape&_&_&Keys).
assert(E:Yn fin next)by(change(Yn(Yj fin)next);rewrite<-Exit;exact Nt).
unfold Yn in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
assert(Ident:target=row)by(exact(Y8P t next next target row(proj1(YiL fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(YlN(Yj t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qb04.
Module Qb05.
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae Qj1 Qab Qag QAQ QKX QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QII.
Import QaT.
Import QGU QaQ Qa8 Qaxm Qazv.
Import Parameters.
Import Qazw QOg QF7 QAQ Qazx Qag.
Theorem YeaT {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->forall fresh next,Yq fresh=hp ->YlN t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run fresh next Id.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeaJ mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqs s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBL(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof YeaI as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeaG en fin rv Me ltac:(exists(n2w YbO);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
change(YlN(Yj t)log(w2n n+1)next fresh);rewrite Exit.
apply(YeaK s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold Yl;change(memory(Yj en)(YhD log i+n2w off)%w=memory s(YhD log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(Yn(Yj en)top);rewrite Entry;exact Ptr.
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae Qj1 Qab Qag QAQ QMq QKX QaE.
Import QaZ ProtectedGlobal.
Import QY.
Import QII.
Import QaT.
Import QFL QGU QaQ Qa8 Qaxr Qaxm Qazv.
Import Parameters.
Import Qazw QOg QF7 QAQ Qag Qb05.
Theorem YeaU {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->YYs s tx log(w2n n)hp rows ->forall fresh next,Yq fresh=hp ->w2n hp<=w2n next ->YYs t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r[<-|I].
- split.
+destruct Group as(h&_&_&_&P&_&_&_&Tx&Fence&Msg&Bound&_);pose proof Dir as(_&_&_&_&Hp&_);unfold Yn in Hp,P;rewrite Hp in P;injection P as<-;rewrite Id;lia.
+exact(YeaT s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order&Keys);split;[exact Order|];destruct Updates as(Sets&Dels).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeaJ mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqs s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBL(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof YeaI as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeaG en fin rv Me ltac:(exists(n2w YbO);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Inner&_) &_).
destruct(Inner r I)as(_&_&_&Apart).
assert(Dist:Yq outer<>Yq r).
{ intro E;destruct(Apart _ _ _ _(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun(tab k:word 64)=>tab=Yq r ->YZV next r k).
assert(Past:Yty en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yl en(YhD log i)off=Yl s(YhD log i)off).
{ intros off Size;unfold Yl;change(memory(Yj en)(YhD log i+n2w off)%w=memory s(YhD log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk&Eq&Region);rewrite Key' in Eq;injection Eq as<-.
destruct Region as(z&B&C' &W&Z&Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
destruct(YeKQ en fin top log n(Yq outer)rv A Me He ltac:(lia)ltac:(lia)ltac:(rewrite Ge,G by(cbn;tauto);exact J)C N Target ltac:(intro E;contradiction)Past Low U Body)as(_&_&_&_&_&_&After).
change(YlN(Yj t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a&k&v&Tab&Key' &_&Region).
change(Yl fin(YhD log i)0=Word(Yq r))in Target';rewrite Target' in Tab;injection Tab as<-;exists k;exact(conj Key'(Region eq_refl)).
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qae Qj1 Qab Qag QAQ QaE Qng.
Import QaZ ProtectedGlobal.
Import Qaf QY.
Import QII.
Import QaT.
Import QGU QaQ Qa8 Qaxr Qaxm Qazv.
Import Parameters.
Import Qazw QOg QF7 QAQ Qag Qazy Qaao.
Theorem YeaV {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\ Yty t log(w2n n+1)(Yw9 s tx(Yq outer)rows).
Proof.
intros M Group Dir Hist Count Low T K(Sets&Dels)Run.
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (Row&Log&_) &_).
pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Old&top&src&Ptr&Align&Grow&Name&_).
pose proof(YI _ _ _ _ Alloc M)as Mm.
destruct(YeaJ mid t outer hp addr(strlit "outer")(strlit "addr")(strlit "inner")Mm ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Site&Entry&Exit&Target&Key&Value&Body).
assert(At:reached Yqs s(Yh guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:YBL(Yh guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
pose proof YeaI as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(YeaG en fin rv Me ltac:(exists(n2w YbO);split;[exact C|right;reflexivity])Body)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(He:Yn en top)by(change(Yn(Yj en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(Yd3A _ _ en fin top log(Yq outer)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Target(reached_root _ _)Body)as(z&last&next&len&R&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yj t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yj fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YeaL z last false rv n(YJ _ _(proj1 Me)_ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:Yty en log(w2n n)(Yw9 s tx(Yq outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab&Key' &Saved&Allowed).
assert(Keep:forall off,off+8<=32 ->Yl en(YhD log i)off=Yl s(YhD log i)off).
{ intros off Size;unfold Yl;change(memory(Yj en)(YhD log i+n2w off)%w=memory s(YhD log i+n2w off)%w);rewrite Entry;apply Old.
destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L&R).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _)by lia;auto. }
destruct(YeKQ en fin top log n(Yq outer)rv(Yw9 s tx(Yq outer)rows)Me He ltac:(lia)ltac:(lia)Je C N Target(or_intror(or_introl eq_refl))Past Low U Body)as(_&_&_&_&_&_&Out).
change(Yty(Yj t)log(w2n n+1)(Yw9 s tx(Yq outer)rows));rewrite Exit;exact Out.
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
Import QZ QU QN QT QJ Qw9 Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qj1 Qab QAQ QN0 Qfk.
Import QaZ ProtectedGlobal.
Import Qat.
Import QaT.
Import Qa8 Qaxm.
Import Parameters.
Import QF7 QAQ Qazz.
Theorem YeaW {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YnB s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->Yyx s log(w2n n)outer rows ->forall row fresh,Yq row=Yq outer ->Yyx t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(YeaM s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YV outer b len ->YC b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjm s hp outer _ _ R S);unfold YC in Cell;lia. }
assert(Pre:Yyx en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->Yl en(YhD log i)off=Yl s(YhD log i)off).
{ intros off Size;unfold Yl;apply Old.
destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _)by lia;exact(Past i Lt). }
pose proof(YeKI en fin top log n(Yq outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key(YrR en hp top outer(YeU s en hp outer R Dom Byte Seg)ltac:(lia)) (YYJ s en hp outer _ _ R Dom Seg Owned)Pre Low Updates Ev)as Done.
change(Yyx(Yj t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(YeHc fin log(w2n n+1)outer rows row(fresh::rows)Done Id).
intros ptr(r&I&E&W);exists r;split;[right;exact I|auto].
Qed.
End Qb08.
Module Qb09.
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qdj Qit QaE QaP.
Import QF7 QcN Qor Qxr QoK QIe Qapf QaxQ QaxF.
Theorem YeaX {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yq src) ->YaS s hp src ->Yep s(Yq src) ->Yav(YV src)outer ->Yav(fun b n=>b=log/\n=YP)src ->w2n log+YP<=w2n hp ->Yau src=32 ->YhN s(Yq outer)bits(Ygu prior) ->evaluate(YeGh,s)=(None,t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaS t top row/\YhN t(Yq row)bits(Ygu(src::prior)) /\YW6 t row(src::prior) /\ Yau row=Yau outer/\YaS t top src/\Yep t(Yq src) /\ Yav(fun b n=>b=log/\n=YP)row/\Yav(YV row)src/\ (forall peer,YaS s hp peer ->Yav(fun b n=>b=log/\n=YP)peer ->Yav(YV peer)outer ->YaS t top peer/\Yav(YV peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeIY s t outer(Yq src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yep en(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q];[left;change(Yep(Yj en)(Yq outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeJ5 s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)as(top&row&P&A&Size&Id&R&O&I&Width&Src&Z&Out&Pair).
destruct(YeIg en fin hp log outer key(Yq src)rv(YiL s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Shape&Peers).
assert(Frame:Yj fin=Yj t)by exact(eq_sym Exit).
assert(Top:Yn t stop)by(change(Yn(Yj t)stop);rewrite Exit;exact Hp).
unfold Yn in Top,P;rewrite P in Top;injection Top as<-.
assert(Eq:target=row)by exact(Y8P t top top target row(proj1(YiL fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(YiL s en hp peer Entry Before)Away Disj)as(Done&Sep).
exact(conj(YiL fin t top peer Exit Done)Sep).
Qed.
End Qb09.
Module Qb0A.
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
Import QbO Qa8 Qau QaK Qbk QaL Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QF7 QcN Qor Qxr QoK Qj1 Qfk QN0 QOg QaxP QQy Qb09.
Theorem YeaY {F}(s t:state 64 F)hp log outer prior key owns peers:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in sourceBase<=w2n hp ->aligned 3 hp ->Ydd s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->owns log YP -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->YhN s(Yq outer)bits(Ygu prior) ->evaluate(Yqs,s)=(None,t) ->exists top row src,Yq src=hp/\Yau src=32/\Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaS t top row/\YhN t(Yq row)bits(Ygu(src::prior)) /\YW6 t row(src::prior) /\Yau row=Yau outer/\YaS t top src/\Yep t(Yq src) /\ Yav(fun b n=>b=log/\n=YP)row/\Yav(fun b n=>b=log/\n=YP)src/\Yav(YV row)src/\ Ya t(strlit "inner")(Yq src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ (forall peer,YaS s hp peer ->Yav(fun b n=>b=log/\n=YP)peer ->Yav(YV peer)outer ->YaS t top peer/\Yav(YV peer)row/\Yav(YV peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YC b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(Yjm s hp outer b n Row Seg);unfold YC in Cell;lia. }
assert(Q:Yep mid(Yq outer) \/YpV(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q].
- left;unfold Yep,Yl in*;rewrite(Old(Yq outer)88);[exact Z|left;auto|].
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yav(fun b n=>b=log/\n=YP)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yav(fun b n=>b=log/\n=YP)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIj s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJ4 mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yav(YV src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YeaX mid t next log outer src prior key(YrR mid hp next outer(YeU s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width(YYJ s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair&Remain).
destruct(Ydi mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaS mid next peer).
{ apply(YrR mid hp next peer);[|lia];apply(YeU s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(Yjm s hp peer b n Before Seg);unfold YC in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End&SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(Yjm s hp peer b n Before Bs).
pose proof(Ydo mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdj Qit QaE QaP.
Import QF7 QcN QoK Qj1 QIe QaxE QaxG.
Theorem YeaZ {F}(s t:state 64 F)hp log outer ptr key b n:let a:=table_arrays_at outer in YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun c len=>c=log/\len=YP)outer -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yq outer) ->YU b n log YP ->evaluate(YeGh,s)=(None,t) ->forall x,YC b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YeIY s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:Yep en(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q];[left;change(Yep(Yj en)(Yq outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YeIf en fin hp log outer key ptr rv(YiL s en hp outer Entry Row)ltac:(unfold Yn;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q ltac:(change(mapped(Yj en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yj t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeIh s hp outer b n Row Older)Cell).
- change(memory(Yj en)x=memory s x);rewrite Entry;reflexivity.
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
Import Qa8 Qau QaK Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QF7 QcN QoK Qj1 Qfk QN0 QOg Qb0B.
Theorem Yeaa {F}(s t:state 64 F)hp log outer key owns peers b n:let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->Ydd s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->owns log YP -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")key ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yq outer) ->YU b n log YP ->evaluate(Yqs,s)=(None,t) ->forall x,YC b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Yqs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGi,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGW s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YV outer b n ->YC b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(Yjm s hp outer base len Row Seg);unfold YC in Cell;lia. }
assert(Q:Yep mid(Yq outer) \/YpV(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Z|Q].
- left;unfold Yep,Yl in*;rewrite(Old(Yq outer)88);[exact Z|left;auto|].
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yav(fun b n=>b=log/\n=YP)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(YeaZ mid t next log outer hp key b n(YrR mid hp next outer(YeU s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YC in Cell;lia.
Qed.
End Qb0C.
Module QxP.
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
Import Qau QbO QbG Qa0 QcP Qat Qfw Qae QBU QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi QaQ Qit QdB Qbl QbC Qdi Qo0 Qeu Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit QeG QQ QbG Qab QJ Qat Qae Qad.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 QaQ.
Theorem YGl {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YC in*;try lia.
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem Yeab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFL s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YFL t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcI s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
apply Write;lia. }
assert(Parts:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yvw s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Yn1 s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaD t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydo s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yp8 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yly s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDS s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QxP.
Module Qb0D.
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
Import QZ QU QN QT QJ Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qj1 Qab QDe Qag QAQ Qez QKX QaE.
Import QaZ ProtectedGlobal.
Import Qat.
Import QII.
Import QaT QaL.
Import QFL QGU QaQ Qa8 Qaxm.
Import Parameters.
Import QF7 QAQ QDe QaK Qag QaxK Qb04 Qb06 Qb07 Qb08 Qb0A QaxS Qb0C Qyo Qez.
Theorem Yeac {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->Yyx s log(w2n n)outer rows ->YlN s log(w2n n)hp outer ->YYs s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YN5 s hp outer addr ->YBL Yqs s log ->evaluate(Yqs,s)=(None,t) ->exists fresh,Yq fresh=hp/\Yau fresh=32/\Ya t(strlit "inner")hp/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\ YQC t tx hp log buf(Yq outer)(fresh::rows)(w2n n+1) /\ Yty t log(w2n n+1)(Yw9 t tx(Yq outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&_);pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YJ3 s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydd s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YeaY s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)as(top&row&src&Addr&Width&Pt&A&Grow&Id&R&O&I&W&Linked&Empty&Out&Inside&Sep&Name&Locals&Rest).
assert(Keep:forall x,YC tx 72 x ->memory t x=memory s x).
{ exact(Yeaa s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yl;rewrite Keep;[exact Cell|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (Yqs,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (Yqs,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (Yqs,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:YnB t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YeJE s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(YeaV s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt&Room&Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite<-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+exact(YeaW s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+exact(YeaS s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+exact(YeaU s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix&Sl)|[E|(r&Ir&Eq&Size)]].
+left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+right;left;exact E.
+right;right;exists r;split;[right;exact Ir|auto].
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qae QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QDN.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QaWV Qdz QaN QaD Qax QKw Qazw.
Lemma Yead {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists en fin,reached YIW s YeIZ en/\mapped en/\locals en=locals s|+(strlit "v",ValWord hp) /\globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\memaddrs en=memaddrs s/\be en=be s/\ (forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(YeIZ,en)=(None,fin) /\Yj t=Yj fin.
Proof.
intros M H Fit Run;unfold YIW in Run.
destruct(YSa _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&body&ls&rt&val&z&last& [= <-] &Look&_&Call&Continuation&Body& ->).
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(YdX entry z(n2w 32)val(proj1 M)eq_refl Call)as(p&P&Room&Limit& -> &Mem&G).
change(Yn s p)in P;unfold Yn in H,P;rewrite H in P;injection P as<-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(YaE value_store _ _ _ _ eq_refl Body)as(en&Store&Rest).
destruct(YaE YeIZ _ _ _ _ eq_refl Rest)as(fin&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
assert(V:Ya b(strlit "v")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybm _ _ _ _ Store)as(L&Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Call)as(D' &_&Byte' &_).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(YI _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(Ys6 b en(Var Local(strlit "v")) (Var Local(strlit "value"))hp(w2n hp)Mb V(N.le_refl _)Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem Yeae {F}(s t:state 64 F)hp row key ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "inner")(Yq row) ->Ya s(strlit "key")key ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists en fin rv,reached YIW s(Yh guestFn_jset)en/\evaluate(Yh guestFn_jset,en)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin/\mapped en/\Ya en(strlit "t")(Yq row) /\Ya en(strlit "key")key/\Ya en(strlit "value")hp/\ globals en=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ memaddrs en=memaddrs s/\be en=be s/\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(Yead s t hp ret M H Fit Run)as(u&last&Site&Mu&Loc&G&Span&Dom&Byte&Old&Write&End).
destruct(YeaJ u last row hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Deep&Entry&Exit&Te&Ke&Ve&Body).
exists en,fin,rv;refine(conj(QY.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _(conj _ _))))))))))).
- change(mapped(Yj en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal(@globals 64 F)Entry)G).
- exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
- intros x B;change(memory(Yj en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qb0E.
Module Qb0F.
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QcN QtM QoK QHg Qj1 Qfk QN0 Qjq Qac QJw Qb01 Qb02 Qaxm Qaxt QKX.
Theorem Yeaf {F}(s t:state 64 F)hp log outer key value n ret:let a:=table_arrays_at outer in YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->YlN s log(w2n n)hp outer ->YBL(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n(Yab hp(n2w(Yau outer)))<=w2n top<=w2n Yy/\Yq row=Yq outer/\ YaS t top row/\YlN t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YeaP _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YV outer b len ->YC b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjm s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:Yep en(Yq outer) \/YpV(Yq outer)next(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)).
{ destruct Query as[Empty|Query].
- left;unfold Yep,Yl in*;rewrite(Old(Yq outer)88);[exact Empty|left;auto|].
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:YaS en next outer)by exact(YrR en hp next outer(YeU s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YHF(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y0L en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,YeKT next outer top r/\YaS fin top r).
{ assert(Same:YeKT next outer top outer)by(unfold YeKT;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(YrR fin next top outer);[exact(proj2(Yd4h en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(YeIc en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj Same(YrR fin next top outer Keep More)).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);exact(conj(YeKV fin next outer top ns ord Moved More)Moved). }
destruct After as(r&Line&Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(Yn(Yj t)top);rewrite Frame;exact Pt|fold next;lia|exact(YiL fin t top r Frame Ready)|].
pose proof(YeaQ _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
apply(YM1 t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeKU next outer top r k Line)|exact Keys].
Qed.
End Qb0F.
Module Qb0G.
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
Import Qbc QaD QT Qaan QU QaE Qit Qw9 QQ QbL QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaao Qaxe Qau QcN QZ QKX Qaxj Qaxp Qaxm Qaxi.
Theorem Yeag {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yq target in YaS s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaS s hp outer ->aligned 3 hp ->YlN s log(w2n n)hp outer ->88<=w2n log ->YBL root start log ->mapped start ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlN t log(w2n n+1)(Yab hp(n2w(Yau target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Yd2v b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2q b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Yd2v b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlN b log(w2n n)hp outer).
{ unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaS b hp outer)by(exact(Yij s b hp outer Mem Dom Byte Row)).
destruct(YeKF root start b last false YGX hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(TargetB:YaS b hp target)by exact(Yij s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=Yau target)by exact(YeKE b hp target bytes TargetB Tb Read).
rewrite<-Bsize,n2w_w2n.
exact(YeKM root start z fin t YGX log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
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
Import Qa8 Qau Qad QT QU QQ QN Qhl Qab QaT QJ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdj Qit QaE QaP.
Import QcN QoK Qaxm QKX QMq Qb0F Qb0G QFL QDe Qapf.
Theorem Yeah {F}(s t:state 64 F)hp log outer key value n ret tx rows:let a:=table_arrays_at outer in YaS s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer -> (Yep s(Yq outer) \/YpV(Yq outer)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride outer)key(Yau outer)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->aligned 3 hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->List.In outer rows ->(forall r,List.In r rows ->YaS s hp r) ->YYs s tx log(w2n n)hp rows ->YBL(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall top row,Yn t top ->YaS t top row ->Yq row=Yq outer ->YYs t tx log(w2n n+1)top(row::YeJ9 row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order&Keys).
destruct(Yeaf s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)as(stop&target&P&A&Grow&Target&R&Done).
unfold Yn in Pt,P;rewrite Pt in P;injection P as<-.
assert(Eq:target=row)by(exact(Y8P t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q[<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply YeJA in Other as(In&Diff);destruct(Hist q In)as(OldOrder&OldKeys);split;[exact OldOrder|].
pose proof(Yeag _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T(Ready q In)Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(YM1 t t log(w2n n+1)(w2n n+1)(Yab hp(n2w(Yau outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(YeJN _ q k top Reg);lia|exact Peer].
Qed.
End Qb0H.
Module Qb0I.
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
Import QZ QU QN QT QJ Qw9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcN Qdj Qad Qaa QaP Qae Qj1 Qab QDe QAQ QN0 Qfk QMq QKX QaE.
Import QaZ ProtectedGlobal.
Import Qat QY.
Import QaT.
Import QFL Qa8 Qaxm.
Import Parameters.
Import QAQ QDe QaxK QKw Qb0E Qb0H Qb0F Qb0G.
Theorem Yeai {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnB s tx hp log buf outer rows ->List.In src rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->88<=w2n log ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YN5 s hp src addr ->YBL YIW s log ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->YlN s log(w2n n)hp outer ->YYs s tx log(w2n n)hp rows ->forall top row,Yn t top ->YaS t top row ->Yq row=Yq src ->YlN t log(w2n n+1)top outer/\YYs t tx log(w2n n+1)top(row::YeJ9 row rows).
Proof.
intros M Dir Ix Count Room Low T K Q(Sets&Dels)Run Outer Prior top row Pt Rt Id.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&Rows&_) &_).
destruct(Yeae s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*;pose proof(Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,YaS s hp r ->YaS en h r).
{ intros r Row;apply(YrR en hp h r);[apply(YeU s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(Yjm s hp r b len Row Seg);unfold YC in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl en(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt Size;unfold Yl;apply Old;destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,YlN s log(w2n n)hp r ->YlN en log(w2n n)h r).
{ intros r Past;apply(YM1 s en log(w2n n)(w2n n)hp h r r(N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(YeJN hp r k h Reg);lia|exact Past]. }
assert(U:YBL(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src&_&Log&_);assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:YN5 en h src addr).
{ destruct Q as[Z|(Alloc&F' &Sep)];[left|right].
- unfold Yep,Yl in*;rewrite Old;[exact Z|].
pose proof(Yjm s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:Yn fin top)by(change(Yn(Yj fin)top);rewrite<-Exit;exact Pt).
assert(Rf:YaS fin top row)by(exact(YiL t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,Yab;apply aligned_align).
destruct(Prior src Ix)as(_&OldSrc).
destruct(Yeaf en fin h log src addr hp n rv(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YJ3 s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N(Move src OldSrc)U Ev)as(stop&updated&Hs&_&More&_).
unfold Yn in Hs;rewrite P in Hs;injection Hs as<-.
change(YlN(Yj t)log(w2n n+1)top outer/\YYs(Yj t)tx log(w2n n+1)top(row::YeJ9 row rows));rewrite Exit;split.
- pose proof(Yeag _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia)Je C N Tab(Ready outer R)A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(YM1 fin fin log(w2n n+1)(w2n n+1)(Yab h(n2w(Yau src)))top outer outer(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(YeJN _ outer k top Reg);lia|exact Other].
- refine(Yeah en fin h log src addr hp n rv tx rows(Ready src Src)He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C(YJ3 s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia)N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+intros q I;exact(Ready q(proj1(Rows q I))).
+intros q I;destruct(Prior q I)as(OldOrder&Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qb0I.
Module Qb0J.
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
Import QZ QU QN QT QJ Qw9 Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qad Qaa QaP Qae Qj1 Qab QAQ QN0 Qfk QaE Qng.
Import QaZ ProtectedGlobal.
Import Qaf Qat QY.
Import QII.
Import QaT.
Import QGU Qa8 Qaxr Qaxm Qazv.
Import Parameters.
Import QAQ Qazy Qaao QKw Qb0E.
Theorem Yeaj {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnB s tx hp log buf outer rows ->List.In src rows ->Yau src=32 ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YBL YIW s log ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->Yyx s log(w2n n)outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\ Yyx t log(w2n n+1)outer rows/\Yty t log(w2n n+1)(Yw9 s tx(Yq outer)rows).
Proof.
intros M Dir Ix Width Count Low T K(Sets&Dels)Run Past Hist.
destruct Dir as(_&_&_&_&H&Fit&J&Cap& (R&L&_) &Owned).
destruct(Yeae s t hp src addr ret M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yab hp(n2w 32))in*;pose proof(Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:YBL(Yh guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(YeaG en fin rv Me ltac:(exists(n2w YbO);split;[exact C|right;reflexivity])Ev)as(_&m&Nm&Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as<-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->Yl en(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt Size;unfold Yl;apply Old;destruct(Yy9 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(Yd3A _ _ en fin h log(Yq src)rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Je C Tab(reached_root _ _)Ev)as(z&last&next&len&Rz&E&Fr&_&_&_&_&_&Names&_).
change(FLOOKUP(globals(Yj t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(Yj fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(YeaL z last false rv n(YJ _ _(proj1 Me)_ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+assert(Seg:forall b len a,YV outer b len ->YC b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(Yjm s hp outer _ _ R S);unfold YC in Cell;lia. }
assert(Pre:Yyx en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _)by lia;exact(Past i Lt)).
change(Yyx(Yj t)log(w2n n+1)outer rows);rewrite Exit.
exact(YeKI en fin h log n(Yq src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key(YrR en hp h outer(YeU s en hp outer R Dom Byte Seg)ltac:(lia)) (YYJ s en hp outer _ _ R Dom Seg Owned)Pre Low U Ev).
+set(A:=Yw9 s tx(Yq outer)rows).
assert(Pre:Yty en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a&k&v&Tab' &Key' &Saved&Allowed);exists a,k,v;rewrite !(Keep _)by lia;auto).
assert(Good:A(Yq src)h)by(right;right;exists src;auto).
destruct(YeKQ en fin h log n(Yq src)rv A Me He ltac:(lia)ltac:(lia)Je C N Tab Good Pre Low U Ev)as(_&_&_&_&_&_&Done).
change(Yty(Yj t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qb0J.
Module Qb0K.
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
Import Qa8 Qau QaK Qbi Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qdj Qit QaE QZ QaP.
Import QcN Qor Qxr QoK Qj1 Qfk QN0 QKw QIe QaxD QaxF Qapf.
Theorem Yeak {F}(s t:state 64 F)hp log outer inner pre post key ret:let bits:=(n2w(Yau outer)*n2w 8)%w in YaS s hp outer ->YaS s hp inner ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer ->Yav(fun b n=>b=log/\n=YP)inner ->Yav(YV outer)inner ->mapped s ->Ya s(strlit "inner")(Yq inner) ->Ya s(strlit "key")key -> (Yep s(Yq inner) \/YpV(Yq inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yc5(table_arrays_at inner))(table_stride inner)key(Yau inner)) ->YhN s(Yq outer)bits(Ygu(List.app pre(inner::post))) ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->exists top updated,Yn t top/\aligned 3 top/\w2n hp+32<=w2n top<=w2n Yy/\YaS t top outer/\ Yq updated=Yq inner/\Yau updated=Yau inner/\YaS t top updated/\ YhN t(Yq outer)bits(Ygu(List.app pre(updated::post))) /\YW6 t outer(List.app pre(updated::post)) /\ (forall peer,YaS s hp peer ->Yav(fun b n=>b=log/\n=YP)peer ->Yav(YV peer)inner ->YaS t top peer/\Yav(YV peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(YeIa s t hp ret M H Fit Run)as(u&last&Mu&Loc&Gl&Span&Dom&Byte&Old&Write&End).
set(next:=Yab hp(n2w 32))in*.
destruct(YeIY u last inner hp key(strlit "inner")(strlit "key")(strlit "v")Mu ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact K)ltac:(unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Words:forall r,Ybi s hp r ->forall b len x,YV r b len ->YC b len x ->memory en x=memory s x).
{ intros r(Base&W&Wide&Rep)b len x S Cell.
change(memory(Yj en)x=memory s x);rewrite Entry;apply Old;pose proof(YcI s hp _ _ _ _ Rep Base Wide b len S);unfold YC in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)Byte).
assert(Names:globals en=globals s|+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal(@globals 64 F)Entry)Gl).
assert(Ri:YaS en next inner)by exact(YrR en hp next inner(YeU s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:Yep en(Yq inner) \/YpV(Yq inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(Yc5(table_arrays_at inner))(table_stride inner)key(Yau inner)).
{ destruct Q as[Z|Res].
- left;unfold Yep,Yl in*;rewrite(Words inner(proj1 Inner)(Yq inner)88);[exact Z|left;auto|].
pose proof(Yjm s hp inner(Yq inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc&Fit' &Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(YeIe en fin next log outer inner pre post key hp rv(YrR en hp next outer(YeU s en hp outer Row De Be Keep)ltac:(lia))Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart ltac:(change(mapped(Yj en));rewrite Entry;exact Mu)Te Ke Ve Qe(YYJ s en hp outer _ _ Row De Keep Owned)Body)as(top&updated&Pt&A&Grow&R&Id&Width&Done&O&I).
destruct(YeIg en fin next log inner key hp rv Ri ltac:(unfold Yn;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe ltac:(change(mapped(Yj en));rewrite Entry;exact Mu)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Linked&Peers).
unfold Yn in Hp,Pt;rewrite Pt in Hp;injection Hp as<-.
assert(Eq:target=updated)by exact(Y8P fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(Yn(Yj t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n Yy)by lia;refine(conj A(conj Range(conj(YiL fin t top outer Frame R)(conj Id(conj Width(conj(YiL fin t top updated Frame Done)_)))))).
split;[change(YhN(Yj t)(Yq outer)bits(Ygu(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(YW6(Yj t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(YrR en hp next peer(YeU s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved&ApartUpdated).
exact(conj(YiL fin t top peer Frame Preserved)ApartUpdated).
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
Import QZ QU QN QT QJ Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qj1 Qab QaxG QDe Qag QAQ Qez QKX QaE.
Import QaZ ProtectedGlobal.
Import Qat.
Import QII.
Import QaT QaL.
Import Qaxu.
Import QFL QGU Qa8 Qaxm.
Import Parameters.
Import QAQ QDe Qag QaxK QaxS Qyo Qez Qb0I Qb0J QKw Qb0K.
Theorem Yeal {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnB s tx hp log buf outer rows ->List.In src rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->Yyx s log(w2n n)outer rows ->YlN s log(w2n n)hp outer ->YYs s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->Ya s(strlit "inner")(Yq src) ->Ya s(strlit "key")addr ->YN5 s hp src addr ->YBL YIW s log ->evaluate(YIW,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\ YQC t tx hp log buf(Yq outer)rows(w2n n+1) /\ Yty t log(w2n n+1)(Yw9 t tx(Yq outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&Rs&_);destruct(Rs src Ix)as(Src& (Width&_) &Log&Sep).
pose proof(Yjm s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(Yjm s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YJ3 s hp log src Src Log)as Away.
destruct(Yeaj s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt&Room&Ptr' &Hist').
destruct(List.in_split _ _ Ix)as(pre&post&Split).
destruct(Yeak s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap(YJ3 s hp log outer Row L)Away Sep M T K Query ltac:(rewrite<-Split;exact Owned)Run)as(top&row&Pt&A&Grow&R&Id&W&Linked&Own&Index&Rest).
assert(Registry:=YeKX rows src row Ix Id ltac:(congruence)Width).
destruct(Yeai s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter&EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(YeIi s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yao s tx off tab ->Yao t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yl;rewrite Keep;[exact Cell|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yap _ _(proj1 message_transaction_pointer) (YIW,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Jf) (YIW,s)(proj1 M)eq_refl _ _ Run)|exact(Yap _ _(proj2 Cf) (YIW,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::YeJ9 row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+refine(conj _(conj(Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
*rewrite Stable by(cbn;tauto);exact Ts.
*lia.
*lia.
*rewrite Stable by(cbn;tauto);exact J.
*rewrite Stable by(cbn;tauto);exact Cap.
*exact(YeJB s t hp top log buf outer rows src row SD Ix Id ltac:(congruence)R Linked Rest).
*rewrite Split;eapply YeHa;[intros v Prev;exact(YeJD pre src post row v ltac:(congruence)Prev)|exact Own].
+eapply YeHc;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix' &Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qb0L.
Module Qb0M.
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
Import QU QN QT QJ Qax6 Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qj1 Qab QDe QAQ QKX QaE.
Import ProtectedGlobal.
Import QaD Qat QY.
Import QII.
Import QaT.
Import QFL QGU QaQ Qa8 Qaxm.
Import Parameters.
Import QF7 QAQ QDe QaK QaxK Qb0A Qb0D Qb0L QGL QKw.
Theorem Yeam {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:mapped s ->Y7 s bs tx msg fence first owns ->YnB s tx hp log buf outer rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->Yyx s log(w2n n)outer rows ->YlN s log(w2n n)hp outer ->YYs s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->YU tx 72 log YP ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yq outer) ->Ya s(strlit "addr")addr ->YN5 s hp outer addr ->Ya s(strlit "key")key ->eval s YEK=Some(ValWord(n2w 1)) ->YBL Yru s log ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->exists fresh,Yq fresh=hp/\Yau fresh=32/\ FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbO/\ YQC t tx hp log buf(Yq outer)(fresh::rows)(w2n n+2) /\ Yty t log(w2n n+2)(Yw9 t tx(Yq outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Rsel:reached Yru s YBo s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached Yru s YIW u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached Yru s Yqs s).
{ pose proof(branch_run YEK Yqs(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached Yru s q st ->YBL q st log).
{ destruct Updates as(Sets&Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqs,s)=(None,u))in Sel.
destruct(Yeac s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)as(fresh&FId&Width&Name&Nu&Room& (mid&row&srcs&Reg&Grow&Id&Du&Pu&Ku&Iu) &Hu).
assert(Fresh:Ygu srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src&Ix&Addr&Size).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(Yjm s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YP).
assert(G:Ydd s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YJ3 s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(YeaY s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(_&_&created&Created&_&_&_&_&_&_&_&_&_&_&Empty&_&_&_&_&Loc&_).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbO)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:Yty u log(w2n n+1)(Yw9 u tx(Yq row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite<-Next in Actual,Pu,Ku,Iu.
destruct(Yeal u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YI _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)as(Nt&Room2& (stop&out&last&Reg' &More&Id' &D' &P' &K' &I') &Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite<-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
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
Import QU QN QT QJ Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qab QAQ QKX QaE QaxU.
Import ProtectedGlobal.
Import QaD Qat QY.
Import QII.
Import QaT.
Import QFL QGU Qa8 Qaxm.
Import Parameters.
Import QAQ QaxK Qb0I QKw QbB Qb0L QGL.
Theorem Yean {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:mapped s ->YnB s tx hp log buf outer rows ->List.In src rows ->Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) ->Yyx s log(w2n n)outer rows ->YlN s log(w2n n)hp outer ->YYs s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->YU tx 72 log YP ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(Yq src)]) ->Ya s(strlit "key")addr ->YN5 s hp src addr ->YBL Yru s log ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\ YQC t tx hp log buf(Yq outer)rows(w2n n+1) /\ Yty t log(w2n n+1)(Yw9 t tx(Yq outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q(Sets&Dels)Run.
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(At:reached Yru s YIW u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:YBL YIW u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[YEK evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq src))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq src))s)in*.
assert(T:Ya u(strlit "inner")(Yq src))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya u(strlit "key")addr)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(Yeal u t tx hp log buf outer rows n src addr ret M(YeJQ s u _ _ _ _ _ _ eq_refl Dir)Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qb0N.
Module QKR.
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
Import QaQ Qa8.
Import Parameters.
Import QxP.
Lemma YvG {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h&_&_&_&H&A&Fit&_).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)Frame).
apply(YGl s t bs tx msg fence first h h owns Runtime H);[unfold Yn;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|intros x _;rewrite(f_equal(@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QKR.
Module Qb0O.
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
Import QU Qbe QaE QaZc QaM QQ QJ Qab QN Qa1 Qae Qad.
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
Import Qbc QaD QT Qaan QU QaE Qit QQ QbL QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau QcN.
Import Qaxj Qaj QKP Qaxd Qaxg.
Lemma Yeao {F} root(start s t:state 64 F)hp log n outer x y ret:YaS s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")(Yq outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Y1k s ->evaluate(Y1k,s)=(Some(panSem.Return ret),t) ->exists z fin,let next:=Yab hp(n2w(Yau outer))in reached root start YMW z/\evaluate(YMW,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals z=globals s|+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s/\be z=be s/\ YSZ s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(YC9 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycyz _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=Yq outer)in*.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ye2e root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Last&Cfin&Gz&Dz&Bz&Lz&Away).
assert(Bsize:w2n bytes=Yau outer)by exact(YeKE s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite<-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yeap {F} root(start s t:state 64 F)hp log outer ret:YaS s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")(Yq outer) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists z fin n,let next:=Yab hp(n2w(Yau outer))in reached root start YMW z/\evaluate(YMW,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\aligned 3 next/\ w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbO/\globals z=globals s|+(strlit "heap_ptr",ValWord next) /\ memaddrs z=memaddrs s/\be z=be s/\YSZ s z hp next log/\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeK4 root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yj t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaE YeK0 Y1k b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeK1 b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &n&N&Room).
change(w2n n<YbO)in Room.
assert(V:reached root start Y1k b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=Yq outer)in*.
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0&_&B0&_).
assert(Rb:YaS b hp outer)by(exact(Yij s b hp outer Mem D0 B0 Row)).
destruct(Yeao root start b last hp log n outer(Word x)(Word y)ret Rb Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)as(z&fin&Site&Pub&Last&Clock&Al&Size&Gz&Dz&Bz&OldMem&Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm&_&Bm&_).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite<-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0O.
Module Qb0P.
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
Import Qbc QaD QT Qaan QU QaE Qit QQ QbL QJ Qab Qfn QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau QcN Qaf QZ QKX Qaxj Qaxp Qaxm Qaxi Qb0O Qaxg Qaxd QKP Qazy Qng Qaj.
Theorem Yeaq {F} root(start s t:state 64 F)hp log n ret target outer:let tab:=Yq target in YaS s hp target ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaS s hp outer ->aligned 3 hp ->YlN s log(w2n n)hp outer ->88<=w2n log ->YBL root start log ->mapped start ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO/\YlN t log(w2n n+1)(Yab hp(n2w(Yau target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YeK4 root start b last ret Next Body)as[Early|(Visit&Work)].
{ left;change(Yx(Yj t)=Yx s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(YaE YeK0 Y1k b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeK1 b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Y1k b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:YlN b log(w2n n)hp outer).
{ unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
assert(Rb:YaS b hp outer)by(exact(Yij s b hp outer Mem Dom Byte Row)).
destruct(YeKF root start b last true YMW hp log n tab(Word x)(Word y)ret outer Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)as(bytes&z&fin&Read&Next' &Pub&Fz&Range&Heap&Safe).
assert(Rt:YaS b hp target)by exact(Yij s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=Yau target)by exact(YeKE b hp target bytes Rt Tb Read).
split.
- destruct(Yeao root start b last hp log n target(Word x)(Word y)ret Rt Mb ltac:(unfold Yn;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room ltac:(pose proof(w2n_lt hp);lia)Tb Old V Tail)as(z' &fin' &Seen&Pub' &Last&Cl' &Az&Sp&Names&_).
rewrite(f_equal(@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(YeaL z' fin' true ret n(YJ _ _(proj1 Mstart)_ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite<-Bsize,n2w_w2n.
exact(YeKM root start z fin t YMW log(w2n n+1)(Yab hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qb0P.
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
Import QU QaE QaM QQ QJ Qab QN Qae Qad.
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
Import QT QU QaE Qit QQ QbL QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau QcN Qaf.
Import Qaxj Qaj QKP Qaxd.
Import Qb0O ProtectedGlobal.
Theorem Year {F}(s t:state 64 F)hp log outer ret:YaS s hp outer ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")(Yq outer) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/Yn t(Yab hp(n2w(Yau outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(Yeap _ s s t hp log outer ret Row M H Fit Bound J Cap T(reached_root _ _)Run)as[Same|(z&last&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)YMW=true)by(vm_compute;reflexivity).
unfold Yn;rewrite(f_equal(@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(Yab hp(n2w(Yau outer))))).
rewrite(globals_check_sound k _(@YuO F k 16)_ Q z last _(YJ _ _(proj1 M)_ _ Site)Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb0Q.
Module Qb0R.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QaE Qit Qaxg QKP QQ Qac QgT Qab Qaj Qaf QJ QkY Qbk QhJ QHU QaK QN Qae Qak Qad.
Open Scope N_scope.
Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del") [Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:YMW=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:exists proto,FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Yeas {F}(s t:state 64 F):evaluate(journal_increment,s)=(None,t) ->exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-;exists x;reflexivity.
Qed.
Import Qb2.
Theorem Yeat {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false) /\ memaddrs en=memaddrs s/\be en=be s/\YSZ s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YeK6 root start s t hp log ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)Log Cap Visit Run)as[Early|(z&finish&next&Here&Pub&Exit&Al&Span&Names&Domain&Byte&Frame&Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(YaE journal_increment(Seq delete_call(panLang.Return(Const(n2w 0))))z finish ret eq_refl Pub)as(u&Inc&Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(YaE delete_call(panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)as(after&Call&End).
destruct(Yeas z u Inc)as(count& ->).
set(u:=set_global(strlit "journal_n")count z)in*.
assert(NamesU:globals u=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z|+(strlit "journal_n",count)= (globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:Yn u next).
{ unfold Yn;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(YeVF s u bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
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
pose proof(Ycs u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(Yke _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+intros off Fit;unfold Yl;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
*left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+split.
*intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
*exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(Yag false)=FLOOKUP(globals s)(Yag false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem Yeau {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\ exists hp next,Yn s hp/\Yn en next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\ memaddrs en=memaddrs s/\be en=be s/\YSZ s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Yeat root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Body&End&Live&Table&Operand&Fields&Keep&hp&top&Ptr&Stop&Al&Span&Bs&Ts&_&_&Dom&Byte&Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.
Theorem Yeav {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en last value,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return value),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(Yeau root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)as[Early|(en&last&value&At&Eval&End&Live&Table&Operand&Fields&Keep&_)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qb0R.
Module Qb0S.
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
Import Qa8 Qau QaK Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qit QaE QaP.
Import QcN Qor Qxr QaxA Qj1 Qfk QN0 Qac Qb0R Qpt Qaj.
Theorem Yeaw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:let bits:=(n2w(Yau outer)*n2w 8)%w in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yav(fun b n=>b=log/\n=YP)outer ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key -> (forall hp,Yn s hp ->YaS s hp outer) ->YhN s(Yq outer)bits(Ygu prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\YaS t top outer/\ YhN t(Yq outer)bits(Ygu prior) /\YW6 t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(Yeat _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Frame&_&Te&Ke&_&_&hp&top&H&Ptr&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;destruct Tables as(hp&xs&ys&zs&H&A&Fit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);specialize(Row hp H).
pose proof(Yij s t hp outer Same D B Row)as R.
pose proof(YYJ s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold Yn;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(YeHD t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,YV outer b len ->YC b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjm s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeIW en fin top outer prior rv(YrR en hp top outer(YeU s en hp outer Row Dom Byte Old)(proj1 Grow)) (YYJ s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R&V&Index).
assert(P:Yn fin top)by(unfold Yn;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(Yn(Yj t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(YiL fin t top outer Frame R)_))).
change(YhN(Yj t)(Yq outer)bits(Ygu prior) /\YW6(Yj t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qb0S.
Module Qb0T.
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
Import Qa8 Qau QaK Qad QT QU QQ QN Qhl Qab QaT QJ Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qit QaE QaP.
Import QcN Qor Qxr Qj1 Qfk QN0 Qac Qb0R Qpt Qaj Qb0S QDe QmE.
Theorem Yeax {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:let bits:=(n2w(Yau outer)*n2w 8)%w in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->Yn s hp ->YeJ8 s hp log key outer prior ->YhN s(Yq outer)bits(Ygu prior) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeJ8 t top log key outer prior/\ YhN t(Yq outer)bits(Ygu prior) /\YW6 t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R&JL&Old&Pair).
destruct(Yeaw s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap(YJ3 s hp log outer R JL)M T K ltac:(intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)as(top&Pt&Al&Fit&Row&Own&Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:w2n hp<=w2n top -> (forall r,List.In r prior ->YaS t top r) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YeJ8 t top log key outer prior/\ YhN t(Yq outer)bits(Ygu prior) /\YW6 t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(Yeat _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;unfold Yn in Pt,H;rewrite Names,H in Pt;injection Pt as<-.
apply Finish;[lia|intros r In;exact(Yij s t hp r Same D B(proj1(Old r In)))].
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:Yn t next)by(change(Yn(Yj t)next);rewrite Exit;change(Yn fin next);unfold Yn;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold Yn in Same,Pt;rewrite Pt in Same;injection Same as<-.
assert(Prefix:forall r,YaS s hp r ->w2n log+YP<=w2n(Yq r) ->YaS en top r).
{ intros r Before Low;apply(YrR en hp top r);[|lia];apply(YeU s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(Yjm s hp r b len Before Seg).
pose proof(YJ3 s hp log r Before Low log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YwH en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df&_&Bf&_).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q&_&L&Sep).
apply(YiL fin t top r Exit);apply(YeU en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c&k&Cs&Start&End).
specialize(Sep c k b len Cs Seg);unfold YC in Cell;unfold YU in Sep;lia.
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
Import Qa8 Qau QaK QT QU QQ QN Qhl Qab QaT QJ Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaE QaP.
Import QcN Qj1 Qfk QN0 Qac Qb0R Qaj QDe QmE QaxG QAQ.
Theorem Yeay {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->YnB s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall x,YC tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
intros x[Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjm s hp outer(Yq outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(Yeat _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaS en next outer).
{ apply(YrR en hp next outer);[|lia];apply(YeU s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjm s hp outer b len R Seg).
pose proof(YJ3 s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YwH en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yj t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeIh s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia].
Qed.
End Qb0U.
Module QUl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdp QZ QT QU Qav Qam QcC Qbp Qd2 QbL Qaf Qaq QJ Qab QhS QN Qa9t.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:clear_storage=Dec(strlit "outer")One(Ybb(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.
Local Definition Yeaz(p:prog 64):bool:=match p with DecCall k _ f[Var Local tab;Var Local key] (Seq(If(Cmp asm.Equal _ _) (panLang.Return _)panLang.Skip) (Seq(If(Cmp asm.NotLower _ _)_ _)_))=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key") |_=>false end.
Local Definition Yeb0 f:=bool_decide(f=strlit "jdel").
Local Definition Yeb1:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition Yeb2(xs:list(exp 64)):bool:=match xs with[Var Local tab;Var Local key]=>bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr") |_=>false end.
Definition Yeb3(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yeb0 f|_=>false end.
Local Definition Yeb4(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>Yeb0 f&&negb(Yeb2 xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Definition Yeb5(p:prog 64):bool:=match p with Seq a b=>Yeb3 a&&negb(Yeb3 b)|_=>false end.
Local Example delete_parent_checked:forallb(Yrn Yeb3(fun _=>false))(functions guestAst)=true/\ forallb(YaF(Yip Yeb3 Yeb5)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Yeb3 Yeb5)(fun _=>true)clear_tail=true/\ Yeb3 clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yeb6 {F}(en s:state 64 F)site:code en=Yi ->reached clear_tail en site s ->Yeb3 site=true ->exists p,reached clear_tail en p s/\Yeb5 p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygi Yeb3 Yeb5(fun _=>false)Decl Parents clear_tail en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yeb5]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Yeb5;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Local Example storage_clear_delete_checked:forallb(Yrn Yeaz Yeb0)(functions guestAst)=true/\ forallb(YaF(Yip Yeaz(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Yeaz(fun _=>false))(fun _=>true)clear_storage=true/\ Yeaz clear_storage=false/\Yeaz journal_del=true/\ forallb(YaF Yeb4 clear_callee)(functions guestAst)=true/\ excludes_site Yeb4 clear_callee clear_storage=true/\ forallb(YaF Yeb5 clear_callee)(functions guestAst)=true/\ scoped_slot(strlit "outer")Yeb5 clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_del_decl:FLOOKUP Yi(strlit "jdel")=Some( [(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma Yeb7 xs:Yeb2 xs=true ->xs=Yeb1.
Proof.
unfold Yeb2;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.
Theorem YZv {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en journal_del s ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs en(tx+n2w 32)%w/\Yl en tx 32=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe&NoOther&Pres).
destruct(Ygi Yeaz(fun _=>false)Yeb0 Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaU Yeb4 clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=Yeb1).
{ apply Yeb7;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];change(negb(Yeb2 args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:Yeb3 site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(YJ _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Within)];[rewrite<-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(Ybb(strlit "ts")32)=Some ?v|-_=>destruct(YcO6 en(strlit "ts")32 v Read)as(holder&tab&G&Access&Cell& ->)end.
rewrite Tx in G;injection G as<-.
destruct(Yeb6(set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)as(parent_site&ReachedParent&Parent).
pose proof(YbRC(strlit "outer")Yeb5 clear_callee NoOther clear_tail Pres(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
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
destruct(YfD key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
Theorem Yeb8 {F}(en s:state 64 F):code en=Yi ->reached clear_storage en journal_del s ->exists site caller,reached clear_storage en site caller/\Yeb3 site=true/\ Yj s=Yj caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygi Yeaz(fun _=>false)Yeb0 Decl Parents clear_storage en s journal_del Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QUl.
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
Import Qa8 Qau QaK QaL QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import Qawu.
Import lemmas.
Import Qit QaE QZ QaP.
Import QcN Qj1 Qfk QN0 Qac Qb0R Qaj QDe QmE QaxG Qb0T QAQ Qyo Qez Qag.
Theorem Yeb9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->YnB s tx hp log key outer prior ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top,w2n hp<=w2n top/\YnB t tx top log key outer prior/\YW6 t outer prior.
Proof.
intros Tables Lo Hi Order M T K(Ts& (Valid&Slot) &Base&Align&H&Fit&J&Cap&Dir&Owned)Run.
destruct(Yeax s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret Tables Lo Hi J Cap M T K H Dir Owned Run)as(top&Pt&Al&Size&Done&Own&Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(Yjm s hp outer(Yq outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yo by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(Yeat _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaS en next outer).
{ apply(YrR en hp next outer);[|lia];apply(YeU s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjm s hp outer b len R Seg).
pose proof(YJ3 s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YwH en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yj t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeIh s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yao t tx 32(Yq outer)).
{ split;[rewrite Dom;exact Valid|unfold Yl in*;change(memory t x=panSem.Word(Yq outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf&Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(Yap _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(Yap _ _(proj2 Jf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(Yap _ _(proj2 Cf)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QUl.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
End Qb0V.
Module Qb0W.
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
Import QZ QN QT QJ Qw9 Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qaa QaP Qab QKX QaE.
Import QaZ ProtectedGlobal.
Import Qat.
Import QII.
Import QaT.
Import QMj.
Import Qaxs.
Import Qaxt.
Import QFL QGU Qa8.
Import Parameters.
Theorem YebA {F}(s t:state 64 F)tx hp top log outer rows count:w2n tx+72<=dimword 64 ->w2n log+YP<=dimword 64 ->count<=YbO ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->YeJm s t tx log ->Yty s log count(Yw9 s tx(Yq outer)rows) ->Yyx s log count outer rows ->YlN s log count hp outer ->YYs s tx log count hp rows ->Yty t log count(Yw9 t tx(Yq outer)rows) /\ Yyx t log count outer rows/\YlN t log count top outer/\YYs t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt Size;destruct(Yy9 log i ltac:(lia)Fit)as(Pos&End).
unfold Yl;apply Frame;right;unfold YC;rewrite Yo by lia;lia. }
assert(Move:forall r,YeKT hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab&key&old&T&K&V&Cases).
exists tab,key,old;rewrite !(Word _)by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(YeKS s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia)Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _)by lia;exact(Ptr i Lt)|split].
+apply(YM1 s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(YeKU hp outer top outer key(Move outer))|exact Keys].
intros i off Lt[->| ->];apply Word;lia.
+refine(YeKW s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb0W.
Module Qb0X.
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
Import QZ QU QN QT QJ Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcN Qad Qaa QaP Qae Qj1 Qab QAQ QKX QaE Qng.
Import QaZ ProtectedGlobal.
Import Qat.
Import QII.
Import QaT.
Import QFL QGU Qa8 Qaxr Qaxm.
Import Parameters.
Import QAQ QaK Qb0P Qb0Q Qb0U Qb0V Qaxr Qaj Qb0W.
Theorem YebB {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:Yam s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")addr ->YnB s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=YbO ->Yty s log(w2n count)(Yw9 s tx(Yq outer)rows) ->Yyx s log(w2n count)outer rows ->YlN s log(w2n count)hp outer ->YYs s tx log(w2n count)hp rows ->88<=w2n log ->YBL(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,Yn t top/\w2n hp<=w2n top/\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbO/\ ((c=count/\top=hp) \/(w2n c=w2n count+1/\top=Yab hp(n2w(Yau outer)))) /\ YnB t tx top log key outer rows/\Yty t log(w2n c)(Yw9 t tx(Yq outer)rows) /\ Yyx t log(w2n c)outer rows/\YlN t log(w2n c)top outer/\YYs t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(Yeb9 s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top&Grow&Dt&Index).
pose proof D as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof Dt as(_&_&_&_&Ht&_).
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+rewrite G;exact C.
+refine(YebA s t tx hp hp log outer rows(w2n count)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=Yab hp(n2w(Yau outer))).
{ destruct(Year s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold Yn in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=Yab hp(n2w(Yau outer)))in*.
assert(Save:forall r,YaS s hp r ->YlN s log(w2n count)hp r ->FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<YbO/\YlN t log(w2n count+1)top r).
{ intros r R Past;destruct(Yeaq _ s s t hp log count ret outer r Row M H Fit ltac:(lia)Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End&Room&Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbO with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=YbO)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+destruct(YeKR s t hp log count(Yq outer)ret(Yw9 s tx(Yq outer)rows)M H Fit ltac:(lia)Log Limit C T(or_intror(or_introl eq_refl))Hist Low Updates Run)as[Bad|(_&_&_&_&_&_&Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab&copied&old&W1&W2&W3&Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yl;rewrite(Yeay s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct(YeKJ s t hp log count(Yq outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
*split;[exact Ks|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qb0X.
Module Qb0Y.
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
Import Qa8 Qau QT QN Qhl Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaP.
Import QcN.
Lemma YebC {F}(s:state 64 F)hp r b n:YaS s hp r ->YV r b n ->w2n(Yq r)<=w2n b.
Proof.
intros((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb0Y.
Module Qb0Z.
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
Import QU QaE QaM QQ QJ Qab QN Qae Qad.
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
Import QT QU QaE Qit QQ QbL QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau Qaf.
Import Qaao Qaxj Qaj Qaxd Qaxg Qazy Qng.
Import Qb0O ProtectedGlobal.
Import Qazv.
Lemma YebD {F}(s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(Yd3A _ s s t hp log tab ret M H Fit Bound J Cap T(reached_root _ _)Run)as(z&fin&top&m&Site&Ev&Exit&Cl&A&Range&Nm&Room&G&_).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YeaL z fin false ret n(YJ _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma YebE {F}(s t:state 64 F)hp log n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(YeaH s t ret M ltac:(exists(n2w YbO);split;[exact Cap|right;reflexivity])Run)as[Same|(_&m&Nm&Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as<-.
destruct(YeK6 _ s s t hp log ret M H Fit Bound J Cap(reached_root _ _)Run)as[Same|(z&fin&top&Site&Ev&Exit&A&Range&G&_)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal(@globals 64 F)Exit:globals t=globals fin).
apply(YeaL z fin true ret n(YJ _ _(proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qb0Z.
Module Qb0a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdp QZ QT QU Qav Qam QcC Qd2 QbL Qab Qaf Qaq QJ QN QhS.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Definition YebF(p:prog 64):bool:=match p with Dec a _ _(Dec b _ _(DecCall c _ f _(Dec _ _ _ _)))=>bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf") |_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition YebG:=[Ybb(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition YebH(xs:list(exp 64)):bool:=match xs with[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&bool_decide(k=strlit "k")&&bool_decide(v=n2w 1) |_=>false end.
Local Definition YebI(p:prog 64):bool:=match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(YebH xs) |_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.
Local Example storage_clear_set_checked:forallb(Yrn YebF is_set)(functions guestAst)=true/\ forallb(YaF(Yip YebF(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip YebF(fun _=>false))(fun _=>true)clear_storage=true/\ YebF clear_storage=false/\YebF setter=true/\ forallb(YaF YebI clear_callee)(functions guestAst)=true/\ excludes_site YebI clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example table_set_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YebJ xs:YebH xs=true ->xs=YebG.
Proof.
unfold YebH;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G&Off) &Name) &Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.
Theorem Y3k {F}(en s:state 64 F)tx:code en=Yi ->reached clear_storage en setter s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->exists tab key,memaddrs s(tx+n2w 24)%w/\Yl s tx 24=Word tab/\ Ya s(strlit "t")tab/\Ya s(strlit "key")key/\Ya s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&Closed&Safe).
destruct(Ygi YebF(fun _=>false)is_set Decl Parents clear_storage en s setter Code Root Off Visit Mark)as(site&caller&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry&Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaU YebI clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=YebG).
{ apply YebJ;destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];change(negb(YebH args)=false)in Good;apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[Ybb(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(YcO6 caller(strlit "ts")24 ptr E)as(holder&tab&T&Access&Cell& ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as<-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end; [injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(YfD key(eq_sym B))as(k& ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qb0a.
Module Qb0b.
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
Import Qce Qa8 Qau QT QN Qhl Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8H QIz Qeg QjA Q0X.
Import QAq SiteTracker.
Import Permutation.
Import Qawk.
Import lemmas.
Import Qit QaP.
Import Qfk QoL.
Import Qb0V Qb0a Qbc QeX.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
End Qb0b.
Module Qb0c.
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
Import QN QT QJ Qax6 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qae Qab QKX QaE Qng.
Import ProtectedGlobal.
Import QII.
Import QaT QaL.
Import QFL QGU Qaxa QaQ Qa0 Qa8.
Import Parameters.
Import QaK Qcy QaT Qaxa.
Definition YebK {F}(s:state 64 F)tx hp log outer rows n:=FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=YbO/\ Yty s log(w2n n)(Yw9 s tx(Yq outer)rows) /\Yyx s log(w2n n)outer rows/\ YlN s log(w2n n)hp outer/\YYs s tx log(w2n n)hp rows.
Theorem YebL {F}(s:state 64 F)bs tx msg fence first owns hp spec r:Y7 s bs tx msg fence first owns ->Yn s hp ->List.In spec tx_rows ->Yao s tx(record_offset spec)(Yq r) ->Ybi s hp r ->Yav owns r.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H I Sl Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeJo s tx _ _ spec _ Tr I Sl)as(q&Q&Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ&Apart).
assert(q=r)by exact(Ya9 s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qb0c.
Module Qb0d.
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
Import QT QU QaE Qit Qw9 QQ QbL QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaxe Qau QcN Qaf Qaxi Qaj QKP.
Import Qaxk Qaxl Qaxm QKX QaP Qaxp Qcv QaS.
Lemma YebM {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:let p:=if deleting then YMW else YGX in mapped s ->88<=w2n log ->w2n log+YP<=dimword 64 ->n<=YbO ->YBL root s log ->reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->Yj t=Yj fin ->Yn z before ->w2n before<=w2n Yy ->Yn t after ->YlN z log n before row ->YlN t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:YeKA p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(YeKM root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:YaK(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(Yh2 p z fin(w2n before)ret(YJ _ _(proj1 M)_ _ Site)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)ltac:(destruct deleting;reflexivity)Floor Run)as(top&Ptr&Grow&_).
unfold Yn in Final;rewrite(f_equal(@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as<-.
intros i I Target;destruct(Keep i I Target)as(key&K&stop&A&B&L&R&Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem YebN {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaS s hp row ->aligned 3 hp ->YlN s log(w2n n)hp row ->88<=w2n log ->YBL(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YlN t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeKG _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys).
exact(YebM false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem YebO {F}(s t:state 64 F)hp top log n tab ret row:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->YaS s hp row ->aligned 3 hp ->YlN s log(w2n n)hp row ->88<=w2n log ->YBL(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/YlN t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(YeKH _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)as[Same|(base&z&fin&Site&Ev&Exit&Room&Range&Az&Hp&Keys)];[left;exact Same|right].
exact(YebM true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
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
Import QZ QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QcN Qaa QaP Qae Qj1 Qab QAQ QKX QaE Qng.
Import QaZ ProtectedGlobal.
Import Qat.
Import QII.
Import QaT.
Import QGU Qa8 Qaxr Qaxm.
Import Parameters.
Import QAQ Qb0c Qb0d Qb0Z Qb0W Qaj.
Theorem YebP {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->YnB s tx hp log buf outer rows ->YebK s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Yw9 s tx(Yq outer)rows tab hp ->YBL body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yn t top ->(forall a,YC tx 72 a ->memory t a=memory s a) ->exists c,(c=n \/w2n c=w2n n+1) /\YebK t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C&Cap&Hist&Ptr&Keys&Inner)T K Good U Run Final Words.
destruct Dir as(_&_&_&Al&H&Fit&Log&Limit& (Row&Jbefore&Members&Pair) &Owned).
pose proof(Yjm s hp outer(Yq outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct(classic(Yx t=Yx s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold Yn in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(YebA s t tx hp hp log outer rows(w2n n)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Cap(N.le_refl _)Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<YbO).
{ destruct deleting;[destruct(YebE s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C Run);tauto|exact(YebD s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count&Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbO with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:Yty t log(w2n n+1)(Yw9 s tx(Yq outer)rows)).
{ destruct deleting.
- destruct(YeKR s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p&z&_&_&_&_&Done)];tauto.
- destruct(YeKQ s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p&z&_&_&_&_&Done);exact Done. }
assert(Save:forall r,YaS s hp r ->YlN s log(w2n n)hp r ->YlN t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(YebO s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(YebN s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+intros i I;destruct(Tables i I)as(q&copied&old&W1&W2&W3&Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off&Ix&Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid&Word);split;[rewrite Dom;exact Valid|].
unfold Yl;rewrite Words;[exact Word|]. unfold YC;rewrite Yo by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+split.
*destruct deleting.
-- destruct(YeKJ s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(YeKI s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
*split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B&Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qb0e.
Module Qb0f.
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
Import Qad QaP Qae Qj1 Qab QMU QAQ QaE.
Import ProtectedGlobal.
Import Qat.
Import QaT.
Import Qa8.
Import Parameters.
Import QAQ Qit QMU Qb0Y.
Theorem YebQ {F}(s t:state 64 F)tx hp next log buf outer rows n:YnB s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+YP<=w2n tx ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->memaddrs t=memaddrs s ->be t=be s ->YSZ s t hp next log ->YnB t tx next log buf outer rows/\forall a,YC tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_&_&_&_&_&_&_&_& (R&Ord&Rs&_) &_).
assert(Tx:forall a,YC tx 72 a ->memory t a=memory s a)by(intros a[L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(YeJG s t tx hp next log buf outer rows D TxEnd ltac:(unfold Yn;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Al Size ltac:(intros k[<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]Cell;[exact(Tx a Cell)| |].
+pose proof(Yjm s hp outer b len R Seg);pose proof(YebC s hp outer b len R Seg);unfold YC in Cell;apply Mem;[left;lia|lia].
+destruct(Rs r I)as(Rr&_&Or&_);pose proof(Yjm s hp r b len Rr Seg);pose proof(YebC s hp r b len Rr Seg);unfold YC in Cell;apply Mem;[left;lia|lia].
Qed.
End Qb0f.
Module QU7.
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
Import QaP Qab Qbi QoL QaE.
Import ProtectedGlobal.
Import Qat.
Import QaT.
Import Qa8.
Import Parameters.
Import QaK Qit.
Lemma YebR {F}(s t:state 64 F)hp next log r:Ybi s hp r ->Yav(fun b n=>b=log/\n=YP)r ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->YSZ s t hp next log ->Ybi t next r.
Proof.
intros(Base&W&Wide&Live)Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(Yma s t hp next _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(YcI s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End).
pose proof(Apart log YP b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold YC in Cell;unfold YU in Gap;[left;lia|lia].
Qed.
End QU7.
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
Import QU QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaP Qac Qab QMU QAQ QaE QaxU.
Import ProtectedGlobal.
Import QNe Qat.
Import QaT.
Import QGU Qa8 Qaxm.
Import Parameters.
Import QAQ QaK Qit QMU QkY QNe Qb0Z Qb0c Qb0e Qb0f QU7 QB7.
Theorem YebS {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YP<=w2n tx ->YnB s tx hp log buf outer rows ->YebK s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Ya s(strlit "value")val ->Yw9 s tx(Yq outer)rows tab hp ->YeJb s tx hp log outer rows ->YBL(Yh guestFn_jset)s log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\w2n c=w2n n+1/\YnB t tx top log buf outer rows/\YebK t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(YEH _ s s t hp log(Yq r)addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K V(reached_root _ _)Run)as(en&fin&rv&next&old&At&Ev&Exit&Cl&Te&Ke&Ve&Al&Size&Room&G&Dom&Byte&Mem).
destruct(YebQ s en tx hp next log buf outer rows(old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybi en next r).
{ refine(YebR s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:Yav(YeJF tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(YeJH en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia)Re Sep Me Te Ke Ve Ev)as(top&Grow&Done).
pose proof(YeJQ fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YC tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(YIf en fin next r addr val rv a Re(proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size)Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(YfK _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(YebP false s t tx hp top log buf outer rows n(Yq r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
destruct(YebD s t hp log n(Yq r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit(proj1 Hist)T Run)as(N&Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as<-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change YbO with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qb0g.
Module Qb0h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw QbG QcP Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QcJ QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit QaE Qbb QbL QkY QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker Qac.
Import Qab QaC QbU QcP QbG.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 QSf QSM QSo QaP QTq QSP QSI QSC Qxr QaT QTx QDO QOm Qu3 QTH QII QGU QTI QjN QCF QRz Qazs QAJ QP6 Qau Qat QeG Qbi QkY Qit QsM QaE Qv8 QaK QQ.
Local Opaque Yi guestAst evaluate.
  Theorem YebT {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydd s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(L++(old++fresh)++warm) /\Yq q<>Yq r/\YV q b len) ->YC b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YEH root start s t hp log(Yq r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YP)by(unfold owns,YS,Yaj,YdF,YbC,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcI s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YC c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YP c k Ol Sg)as Sp.
apply Jf;unfold YC,YU in*;lia. }
assert(Gen:Ydd en next owns G).
{ apply(Yly s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]]; [apply Bnd;unfold owns,YS,Yaj,YdF,YbC;left;left;left;split;reflexivity|apply Bnd;unfold owns,YS,Yaj,YdF,YbC;left;right;split;reflexivity|apply Bnd;unfold owns,YS,Yaj,YdF,YbC;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:Yav(fun c k=>c=b/\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,YS,Yaj,YdF,YbC;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,YS,Yaj,YdF,YbC;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,YS,Yaj,YdF,YbC;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(YfK _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Yla en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]];[apply Jf;unfold YC in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import QII QGU Qxr.
Lemma YebU {F}(s:state 64 F)tx log address xs ys count: (forall ptr,Ygu xs ptr ->Ygu ys ptr) ->Yty s log count(Yw9 s tx address xs) ->Yty s log count(Yw9 s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab&k&v&W&K&V&Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
  End Qb0h.
Module Q7X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QaK Qw9 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QaC QP6 QaK QQ QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSC QaT QTx QDO QOm Qu3 QTI QjN QCF QRz Qng QSP QRJ QSI QTH QAJ QU0 QII QGU QFL Qxr Qat Qw9 Qaa.
Local Opaque Yi guestAst evaluate.
  Theorem YebV {F}(e:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbO ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQC e tx floor log kbuf address prior(w2n rn) ->Yty e log(w2n rn)(Yw9 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YeXX e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->forall w,witer Qng.journal_guard journal_body e w ->YeXb e w tx floor log kbuf address prior rn/\YeXX w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(YeXc e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx&Ox&Dx);split;[exact(YeXA x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(YeXT x y tx log E Ox)|exact(YeXW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(YeXd e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(YeXe e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
  Theorem YebW {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbO ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQC e tx floor log kbuf address prior(w2n rn) ->Yty e log(w2n rn)(Yw9 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam e bs pl rows n bo arr tx log builder msg fence first ->YuM e tx log ->Yu9 e bs pl rows n bo arr tx log builder msg fence first L -> (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p) ->witer Qng.journal_guard journal_body e w ->YsU w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YebV e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After(conj Re(conj OH(YeXy e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)as((At&Dw&count&Le&Count&Keep&Dfull) & (Rw&Ow&Xw)).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp&outer&rws&Reg&_&Id&Dir&_).
pose proof Dir as(_&_&_&_&H&_).
exists count,prior,(List.filter(fun r=>bool_decide(Yau r=32))rws).
assert(Cc:w2n count<=YbO)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab&key&o&W0&W8&W24&Kn).
destruct(Yy9 log i ltac:(lia)Fit)as(Ps&Es).
assert(Jc:forall off,off+8<=32 ->Yl w(YhD log i)off=Yl e(YhD log i)off).
{ intros off O;unfold Yl;apply Keep;right;unfold YC;rewrite Yo by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yl in*;rewrite Keep;[exact Gc|left;unfold YC;rewrite Yo by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src&Is&Ad&B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
  End Q7X.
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
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTI QjN QCF QRz Qng QTH QAJ QU0 Q7X.
Local Opaque Yi guestAst evaluate.
Lemma YebX {F}(u:state 64 F)args b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")args b ls rt ->b=Yh guestFn_state_restore.
Proof.
intros C(vs&_&Lk&_).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as<- _ _;reflexivity|discriminate Lk].
Qed.
    Import Qbs.
  Theorem YebY {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->memory y=memory x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsU y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0&pr0&L0&N0&C0&D0&T0&R&O0).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
apply(YeYB x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold Yn in*;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QSU.
Module Q76.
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
Import QJ Qab QT QfG.
Open Scope N_scope.
Import Parameters.
Import Qab QJ QbD Qdu.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
  Lemma YebZ f args tag key h:tag=strlit "EvmErr" ->YcR root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->Yej root start P h ->Yej root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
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
End Q76.
Module QOP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qp8 Qac Qaq QN QT QfX QQD Q76 QbD Qdu Qbc Qaj Qab QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p||ev_store p.
Definition Yeba(handler:prog 64->bool)(p:prog 64):bool:=match p with|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont") |panLang.Return _=>true|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&Ye8 handler(YF1 finish_allow)h|_=>base_leaf p end.
Definition return_value(dv:exp 64)(offset:N):bool:=match dv with|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty") |Const w=>(offset=?128) &&(w2n w=?0) |_=>false end.
Definition Yebb(p:prog 64):bool:=match p with|panLang.Store de dv=>match Yj6 de with Some k=>return_value dv(w2n k)|None=>false end|_=>false end.
Definition Yebc p:=base_leaf p||Yebb p.
Example return_finish_checked:Ye8(Yeba Yebc)(YF1 finish_allow)(Yh guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 Yi guestAst evaluate.
Lemma Yebd handler p:Yeba handler p=true ->base_leaf p=true \/ (exists k e,p=Assign Global k e/\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\tag=strlit "EvmErr" /\f=strlit "create_finish" /\ Ye8 handler(YF1 finish_allow)h=true.
Proof.
intros L;destruct p;cbn[Yeba]in L;try(left;exact L).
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
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->Yej root start P(Assign Global k e).
Hypothesis store:forall de dv,Yebb(panLang.Store de dv)=true ->Yej root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcR root start P site f args.
Local Lemma Yebe p:base_leaf p=true ->Yej root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdD _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.
Local Lemma Yebf p:Yebc p=true ->Yej root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(Yebe p H)|].
destruct p;cbn[Yebb]in H;try discriminate H;now apply store.
Qed.
Theorem Yebg:Yej root start P(Yh guestFn_finish_child).
Proof.
refine(Yd3z root start P transfer(Yeba Yebc)_ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(Yebd Yebc p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(Yebe p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply(YebZ root start P framed);[reflexivity| |].
+apply calls;[reflexivity|cbn;split;reflexivity].
+exact(Yd3z root start P transfer Yebc Yebf finish_allow calls mapped_start h H).
Qed.
End Effects.
End QOP.
