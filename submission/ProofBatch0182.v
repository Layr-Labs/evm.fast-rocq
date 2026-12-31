From Candidate Require Import ProofBatch0135 ProofBatch0019 ProofBatch0181 ProofBatch0117 ProofBatch0089 ProofBatch0055 ProofBatch0136 ProofBatch0077 ProofBatch0035 ProofBatch0003 ProofBatch0021 ProofBatch0037 ProofBatch0040 ProofBatch0036 ProofBatch0007 ProofBatch0000 ProofBatch0057 ProofBatch0070 ProofBatch0074 ProofBatch0011 ProofBatch0051 ProofBatch0002 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0047 ProofBatch0065 ProofBatch0023 ProofBatch0018 ProofBatch0045 ProofBatch0075 ProofBatch0013 ProofBatch0046 ProofBatch0130 ProofBatch0116 ProofBatch0006 ProofBatch0086 ProofBatch0088 ProofBatch0054 ProofBatch0012 ProofBatch0087 ProofBatch0076 ProofBatch0078 ProofBatch0059 ProofBatch0132 ProofBatch0058 ProofBatch0085 ProofBatch0064 ProofBatch0044 ProofBatch0101 ProofBatch0084 ProofBatch0034 ProofBatch0032 ProofBatch0028 ProofBatch0039 ProofBatch0053 ProofBatch0118 ProofBatch0090 ProofBatch0082 ProofBatch0079 ProofBatch0128 ProofBatch0134 ProofBatch0069 ProofBatch0068 ProofBatch0067 ProofBatch0080 ProofBatch0093 ProofBatch0095 ProofBatch0052 ProofBatch0066 ProofBatch0020 ProofBatch0029 ProofBatch0026 ProofBatch0056 ProofBatch0014 ProofBatch0041 ProofBatch0010 ProofBatch0092 ProofBatch0004 ProofBatch0142 ProofBatch0138 ProofBatch0103 ProofBatch0143 ProofBatch0126 ProofBatch0125 ProofBatch0091 ProofBatch0081 ProofBatch0104 ProofBatch0139 ProofBatch0124 ProofBatch0105 ProofBatch0022 ProofBatch0114 ProofBatch0119 ProofBatch0144 ProofBatch0146 ProofBatch0145 ProofBatch0096 ProofBatch0060 ProofBatch0127 ProofBatch0063 ProofBatch0102 ProofBatch0156 ProofBatch0098 ProofBatch0099 ProofBatch0100 ProofBatch0111 ProofBatch0097 ProofBatch0122 ProofBatch0121 ProofBatch0062 ProofBatch0109 ProofBatch0072 ProofBatch0157 ProofBatch0009 ProofBatch0163 ProofBatch0171 ProofBatch0038 ProofBatch0115 ProofBatch0131 ProofBatch0150 ProofBatch0148 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0071 ProofBatch0061 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0120 ProofBatch0129 ProofBatch0160 ProofBatch0164 ProofBatch0154 ProofBatch0106 ProofBatch0177 ProofBatch0137 ProofBatch0140 ProofBatch0073 ProofBatch0141 ProofBatch0147 ProofBatch0149 ProofBatch0151 ProofBatch0113 ProofBatch0158 ProofBatch0155 ProofBatch0162 ProofBatch0159 ProofBatch0172 ProofBatch0161 ProofBatch0178 ProofBatch0165 ProofBatch0017 ProofBatch0015 ProofBatch0179 ProofBatch0123 ProofBatch0083 ProofBatch0133 ProofBatch0166 ProofBatch0170 ProofBatch0180 ProofBatch0167 ProofBatch0169 ProofBatch0108 ProofBatch0174 ProofBatch0173 ProofBatch0175 ProofBatch0176 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder SourceFacts.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Lia Relations ZArith List Classical_Prop.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof pan_simpProof pan_structsProof pan_to_wordProof loop_liveProof crep_arithProof crep_to_loopProof.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From InitE.Compilation Require FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep FrontendLoops.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
Module Qek1.
  Import Qcjz QVZ Qcjo Qejk Qeju Qcjy Q7z QcDd QWu Qbs QckP Qcjv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPk QJ QQ Qdu QjA Qq9 Qfi QgI Qad Qaa QU Qac QN QT QWs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb0l.
Import QcQ Qhl.
Import QEl Qcb0 Qcau Qao Qaa QcK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjx QGV QSM.
Section Words.
Context {Yja:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc6 u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YCo ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YitP s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG y msg).
{ exact(YHp sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YmC sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGi sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YQ5 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvn sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yu7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvN sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End Qek1.
Module Qek2.
  Import QckR Qcjz Qa2 Qm4 Qag Qejk Qeju Qcjy Q7z QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU QcK.
Local Opaque evaluate Yi guestAst.
Import Qxe QUs.
Import SourceSemantics Parameters.
Import QGV Qlf Qaa Qae Qad.
Import QpX SiteTracker QSM.
Import QEl Qcb0 Qcau Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjv.
Import Qcjs QcdY QcDc QqV Qyi Qag QhU Qch QjQ.
Section Words.
Context {Yja:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgN head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Yc6 entry tx ->cache_below entry written -> (live t/\Yc6 t tx) /\cache_below t written/\ (loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhhl head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhhj head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qch.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcNl _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpM _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yu7 entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbP journal_key _(YbL journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(Yije entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End Qek2.
Module Qek3.
  Import Qcjz Qck1 Qcjd Qcjo QhH QaT Qejk Qeju Qejv Qcjy Q7z Qcju Qcjv QbS QU Qaq QckV QbJJ QdZ QaQ Qau Qah QQ QcK Qao QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaU Qan Qxe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgC Qcjx QEl Qcas QxR QF2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck0 QaQ QSM QjA Q49 QZ Qa7.
Import Q7a QckW QVq QbMz QaD QPD Qp6 Qck4 QaC Qat QCc Qdo Qhl.
Section Words.
Context {Yja:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmD x ->QJ.entry_call x(strlit "recover_authority")[Ytm]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ child msg tab a)child in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Yc6 x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YkI owns key)written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Yc6 t tx/\Yca 20(YkI owns key)key/\ (loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YmD(strlit "recover_authority")[Ytm])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YmD child[Ytm]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(Yds u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(Yfu2 call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaE _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YSq warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YBh call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:YZ sub bs tx msg fence first(YkI owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAc z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YkI owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YCo fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YmD[Ytm]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qek3.
Module Qek4.
  Import Q2T QVZ QLp QQ8 QaE Qm4 Qg5 Qejk Qcjy Q7z QcDh QcDf Qcju Qcjv QQV Q49 Qa2 Qah Qfp Qaj.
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
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaT Qa7 QY QQ QN QT Qaf QJ QZ QaP QaE Qiq Qdr QcF Qac Qab QHZ QHn Qaa.
Import panLang.
Import Q5v QEJ Qaj Qbs Qaa.
Import QNh QhU Qwg QxR Qcr Qag QbLg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclS QcGt QjA Q7y Qah Qd2 Qai QG Qyc.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qae Qat Qyc.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q QcQ Qai Qd2 Qan Qg5 Qhu QY Qbm Qyc.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Q5v Qau Qa7.
Local Opaque evaluate Yi guestAst.
Import QcGt Q5v QbLg QcGu.
Import QEl QF2 Qcas QbIe QaEu Qfx Qdj Qao QcHJ Qd2 Qck0 QbMy Qaa QjA Q49 QZ QWu Qk3 Qa7 Qyc.
Import Qcjx Q5W QPk QGV QSM Qcjz Qejk Qeju.
Section Words.
Context {Yja:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaZ r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ child msg tab a)child addresses Ex in live entry/\Yc6 entry tx ->(live t/\Yc6 t tx) /\ (owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yez tx log entry ->(untouched_message msg)entry tx fence ->Yez tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y4F entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yu7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmC entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y6L input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(YhV after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbP key _(YbL key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkD entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrs)(functions guestAst)=true/\ keeps_key journal_key Yrs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YF6 _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y48 depth entry _(YJ _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ydy9 input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhhn entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYr entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yd6 t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhhp entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvn entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y4R child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YVN entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhoi t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qek4.
Module Qek5.
  Import QQ8 QVZ Qcjo Qay.
Import Q2T Qejk Qcjy Q7z QcEJ QcE6 Qcju Qvm Qcjv Qag Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaC QaT Qa7 QY QQ QN QT QJ QaP QbW Qiq Qdr QcF QER Qac Qab Qb4G QHZ QHn QbS Qaa.
Import panLang.
Import Q5v QEJ Qbs Qaa.
Import QNh QjQ Qwg QxR Qag QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qp8 Qa8 Qbx Qaq QhH QaI Qfp QjA QcK QjQ Qgf Qd8 Qak QdH QaC Qae QfD QbS Qat Qaa Qac Qay QcF QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEl QF2 Qcb0 Qa7 Qao QSA QZH QCc Qaq Qbm QcQ Qcb6 Qcjx Qcjz QcDA QGV QSM QWu Q49 Qxe Qejk Qeju.
Section Words.
Context {Yja:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ ev msg tab a)ev addresses Ex u/\Yc6 u tx).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmC s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
assert(Hi:w2n(YD bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(YhiX s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhh7 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhis s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvn s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yu7 s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(Ylh tab)u ->YN(Ylh tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YD bs)) ->reached Ycy origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydu Ycy=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjL en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkT.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qek5.
Module Qek6.
  Import Q2T QVZ QLp QQ8 QaE Qejk Qcjy Q7z QcDd Qcka Qcju Qcjv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat QfD Qfx Qbs Qae Qaa QaG QaN Qab QJ QG QQ QN QT QaI Qfp ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhl QaG QSD QPk Qak Qvy Q49 QWs Qao Qxe Qlf.
Import QFK Qbz.
Import Qcjx QEl Qcau Qcb0 QbRE Qbf Qk1.
Import HostMemory.
Section Words.
Context {Yja:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YpT f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qk1.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb2 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YpT in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ frame msg tab a)frame addresses Ex in mapped x ->YE x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YpT f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Yc6 call tx ->(live t/\Yc6 t tx) /\ (w2n log+YP<=w2n tx ->Yez tx log call ->(untouched_message msg)call tx fence ->Yez tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,YiZ pl bo a \/YiJ frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YitW x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yenf x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhB body call a(proj1 M)(YTd x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YGi call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YvN call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YZM frame Fr).
Qed.
End Words.
End Qek6.
Module Qek7.
  Import Qcjz QVZ Qcjo Qm4 Qejk Qeju Qcjy Q7z QcDd QWu Qcjw QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaW Qbm QaU QcK Qbj.
Local Opaque evaluate Yi guestAst.
Import Qxe QUs.
Import SourceSemantics Parameters.
Import QGV QbJF QbJD Qfi QgI Qlf Qaa Qad Qbj.
Import QpX SiteTracker QSM.
Import QbKx QEl Qcb0 Qcau Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjv QbJf QcDO QcCy Qex QjQ.
Section Words.
Context {Yja:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yi2=[] /\ allcalls(strlit "validate_authorization_checks")Yi2=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YlI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG s msg) /\ YiQ s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Yc6 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start YgN head ->lreach YgN head Yi2 m ->evaluate(Yi2,m)=(r,last) ->YaZ r ->lower<=clock last -> (forall q f xs u b ls rt o t,YKi f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yi2 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YCo s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKi f=true ->lreach Yi2 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yf0 _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybon q=true ->lreach Yi2 m q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(Yfir start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfim s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yu7 s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YQ5 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Yl7 _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvn s mid written second hp _ Pair H Top(Yl7 _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YmC s h0 hp H0 H)as Eq0;subst h0.
refine(YGi s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(Yl7 _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YvN s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yj;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yac hp(n2w 24))<=scratchStart)in Cap.
rewrite Yo by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yi2 m YVF mid)by(exact(Yqu _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YET YVF mid Joint(fun _=>false)Yit7 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Yaa _ _ _ _ Caller)as VC.
pose proof(YbI _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yit8 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhhW m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qek7.
Module Qek8.
  Import QaE Qcjn Qck1 Qcjo QcjY Qejm Qejt Qejv QhH Qck7 Qejw Qcjr Qcjy QckL Q7z Qejz QckO Qdw Qek0 QdH QckQ QcDT Qek1 Qcju Qcjs QckS Qaw Qek2 QcDY Qcjv QckT Qch QjQ QcCy Q7a QckX Qek3 Qck6 Qag Qa8 QcvP QCc Qek4.
Import Qcjz QckZ Qbx QHe QaC Qat Qejk Qeju Qek5 Qyc QgC QckV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl Qaq QcK Qcl QOH QQg Qaw Qq9 Qfi QgI QcF QaQ QbKS QjA QaC QbS Qat Qfx Qbs Qae QZ Qaa Qad QaG QaN Qdj QY Qab Qaj QaW QJ QG QQ QN QT Qac QaI Qfp QU Qai Qbj ProtectedGlobal Qag.
Import Qyc QCY QIu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QWs QbS Qao.
Import QGV QFK.
Import QbLX Qau SiteTracker QSM QbKw.
Import Qckb Qcjx Qckc Qejk Qek6 Qcjk QcvQ QQV QUs QOa QbIk Qxe Qca Qlf Qbm Qab.
Import Qd2 Qan QaQ Qai QjA QSD.
Import Q49 Q19 Qbj.
Import QCY QVr QIu QHe QWz Qhl QdZ.
Import Q33 QCc.
Import Q18 QaC Qat Qay.
Import QSA QXk Qfx Qaw Qaa QcK QUT Qvy Qcl Qag Qaq QEl Qq9 Qfi QgI QJ QTC QF2 Qwg QQt Qdw Qyc.
Import QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw QbS Qbj QaG QgI QQ QaI Qdj Qfx Qyl Qac Qai QJ QaW Qab Qaj QOH QcF Qq9 Qfi QjA Qfp QY QaQ QN QG Qae Qbs Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QaU QXz Qao Qckd QbJJ QdZ Qfi.
Import Qcke Qckg Qckh QcDS Qex SiteTracker QGV QUs QpX.
Import Qejk Qek7.
Section Words.
Context {Yja:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start Ycy call ->Yx call=Yx after -> (exists depth,reached YaA after Ya0 depth/\Yx depth=Yx after/\reached Ya0 depth Ycy call) ->YE call frame ->Yzl after msg tab ->Yj after frame 168=Word tab -> ~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBF head Ym7 written 20 24 second ->Yys head second upper 20 24 ->Data frame head ->YTn call head written ->reached Ycy call YgN head ->evaluate(YgN,head)=(r,last) ->YaZ r ->lower<=clock last ->Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,YiJ frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->Yh6 start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->YsE after msg bs ->YO2 after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbC x log) ->Yc6 after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(YiZ pl bo a \/auth_band start bs a) \/YiJ frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbj.reached_byte_order _ _ _ _ Global),(Qbj.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yy2 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfoJ call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfoO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfg8 head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y4R frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YD bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Yc6 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkI owns key)hp second watch frame owns(Extra key)x/\Yc6 x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YkI owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YCo x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkI owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach YgN head YmD sc ->QJ.entry_call sc(strlit "recover_authority")[Ytm]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YmD sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Yca 20(YkI owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Path))as Ru.
assert(Cur:YE u frame).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YCo x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yit4 after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfg8 head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:YZ y bs tx msg fence first owns).
{ exact(YdZ y bs tx msg fence first(YkI owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkI owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached Ycy call b entry ->mapped entry -> (forall field x,reached b entry(Ylh field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key Ydu Ycy=true)Inside));exact Key. }
assert(Child:YE x frame).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\YZ sub bs tx msg fence first Kx/\Yca 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(Ylh ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=YkI owns selected in YKi f=true ->List.In f loop_readers ->lreach YgN head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(YitT f)key/\Yca 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbI _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Ylh field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key).
{ intros field x Vis Ne.
rewrite(Qch.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YitU entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach YgN head YmD sc ->P sc ->lreach YmD sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yca 20(YkI owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lq))as Mu.
destruct(Yitb sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YRN Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Yite head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(Yita head sc y o lower P(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y64 check[Ytm;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YkI owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YE u frame)by(unfold YE;rewrite G;exact Active).
destruct(YpT f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjk _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YitZ head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(Yhhg f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached Ycy call p x ->Ya x(strlit "addr")key ->Yca 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Yc6 x tx ->(live y0/\Yc6 y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YitR _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yab _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhhc m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qch.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcN u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjk _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yab _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Words.
End Qek8.
Module Qek9.
  Import QcjY Q2T Qcjg Q18 Qvm QhH Qejk Qejm Qejr Qyc Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaC QaT Qa7 QY QQ QN QT QJ QaP QaE Qiq Qdr QcF QER Qac Qab Qb4G QHZ QHn QbS.
Import panLang.
Import Q5v QEJ Qbs.
Import QNh QjQ Qwg QxR QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclS QcGt QjA Q7y QG Qyc.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qp8 Qaq QhH QaI Qfp QjA QcK QjQ Qd8 Qak QdH QaC Qae QfD QbS Qat Qac Qay QcF QaU Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEl QF2 Qcb0 Qa7 Qao QHe QSA QZH QCc Qaq Qbm QcQ Qyc.
Section Words.
Context {Yja:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(Ylh tab)u ->YN(Ylh tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjL en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkT.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qek9.
Module QekA.
  Import QcjY Q2T Qm4 Qcjg Q18 Qvm Qg5 QhH Qejk Qejm Qejr Qyc Qfp Qaj.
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
Import Qat Qau Qfq Qae QaC QaT Qa7 QY QN QT Qaf QJ QZ QaP QaE Qiq Qdr QcF Qab QHZ QHn QbS Qaa.
Import panLang.
Import Q5v QEJ Qaj Qbs Qaa.
Import QNh QjQ QhU Qwg QxR Qcr Qag QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclS QcGt QjA Q7y Qd2 Qai QG Qyc.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QSP QjA QcF QT QG QJ Qaf Qae Qat QaC QbS Qyc.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q QcQ Qai Qd2 Qg5 Qhu QY Qbm Qyc.
Import panProps.
Import QjQ.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Qb4F Q5v Qau Qa7.
Local Opaque evaluate Yi guestAst.
Import QcGt Q5v QbLg QcGu.
Import QEl QF2 Qcas Qb9n Qb3o Qhk QbIe QaEu Qfx Qdj Qao QcHJ Qb4F Qaa Qd2.
Section Words.
Context {Yja:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth YaL en ->reached YaL en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaZ r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YJ _ _ C _ _ Hit)as Code.
destruct(Y4F s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkT).
pose proof(Y6L input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkD s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(YhV after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrs)(functions guestAst)=true/\ keeps_key journal_key Yrs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YD bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yenn input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(YdZ s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(YhV after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YVN s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YPX t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YF6 _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y48 depth s _(YJ _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yo by lia;reflexivity).
split.
-- exact(eq_trans(Yf3h input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yo by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End QekA.
Module QekB.
  Import Q19 QcjY QcjZ Qcja Qcjf Qcjg Qcje QcvU QcvV QaE Qejk Qejm Qejn Qejo Qejp Qejq Qejr Qek9 QekA.
Import QPK QVr QHe QWz Qhl.
Import Q33.
Import Q18 QaC Qat Qay.
Import QSA QXk Qfx Qkk QcK QUT QuA QBT Qcl Qak Qag Qaq QEl Qfi QgI Qqz QJ Qcc Qhk QTC QF2 Qwg QQt Qyc.
Import QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qcc QbS QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QJ Qab Qaj QOH QcF Qfi QjA Qfp QY QN QG Qbs Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QaU QXz Qao QcvS QaI.
Import Qejk Qejs.
Section Words.
Context {Yja:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YE after frame ->mapped depth ->reached preparation after Ya0 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya0 depth YaL en ->YgA en(frame+n2w 112)%w) ->YjMX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Qejs.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yj after frame 112=Word msg ->forall site f args x body ls rt o y,YEk f=true ->YN site f args ->reached Ya0 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(YsH after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YE depth frame)by(unfold YE;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycm depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yd4 frame)by(apply Ylw;rewrite<-(proj2 M);apply(Ycm depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YE call frame).
{ unfold YE;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaj _ _(proj1 active_writer_table)Ya0 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YEk in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd1n depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yj in*;rewrite Mem;exact NZ)ltac:(unfold Yj in*;rewrite Mem;exact Env)ltac:(unfold Yj in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbI Ya0 depth site x _ args YaL ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbI Ya0 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbI YaL call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last Qhl.Yti fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qhl.Yti Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfnw u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End QekB.
Module QekC.
  Import Qcjk Qcjm Qxe Qlf Qab Qg2 QaQ Qai QjA QSD QcbB Qbj QVr QWz Qhl Qcb5 Qcb6 QaC Qat Qay QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QEl Qq9 Qfi QgI QJ Qcc Qhk QTC Qvm QF2 Qwg Qcaz.
Import QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qcc Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QJ QaW Qab Qaj QOH QcF Qq9 Qfi QjA QbV Qfp QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qao Qg2 QaQ Qai QjA QSD.
Import Q19 Qbj.
Import QVr QWz Qhl.
Import Q33.
Import Q18 QaC Qat Qay.
Import QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QEl Qq9 Qfi QgI QJ Qcc Qhk QTC Qvm QF2 Qwg QQt.
Import QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qcc Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QJ QaW Qab Qaj QOH QcF Qq9 Qfi QjA QbV Qfp QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao QVr QWz Qhl.
Import Q33.
Import Q18 QaC Qat Qay.
Import QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QEl Qq9 Qfi QgI QJ Qcc Qhk QTC Qvm QF2 Qwg QQt.
Import QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qcc Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QJ QaW Qab Qaj QOH QcF Qq9 Qfi QjA QbV Qfp QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao QcvR QcvQ Q19 QSh Qckc Qdj Qejk Qek8.
Open Scope N_scope.
Import QSh QcvS QcvW QcvR Qcjn QcjY Qcjo Q19 QcvQ QaA Qap QQ8 Q3m QLp Qejk Qejm Qejt Qek8 QekB.
Section Words.
Context {Yja:MessageWords}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->Yez tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YD bs)(Ydk(YD bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(YkT _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjMZ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,Yez tx log q/\(untouched_message msg)q tx fence ->YZ q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->Yez tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaD YF preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YCs p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(YsH p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya0 depth YaL en ->YgA en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycn _ _ _ U P)as(Up&Pp).
refine(YuR start p depth en cut child _ M(Qaw.Yab _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(YsH p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG depth msg)by exact(Yy2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YE depth child)by(unfold YE;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End QekC.
Module QekD.
  Import QVr QWz Qhl.
Import Q33.
Import Q18 QaC Qat.
Import QSA QXk Qfx QbV QcK QUT Qag Qaq QEl QJ QTC QF2 Qwg QQt Qyc.
Import Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qwi QbS QaG Qah QQ QaI Qfx Qyl Qac Qai QJ Qab Qaj QOH QcF QjA QbV Qfp QY QN QG Qae Qbs Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QdD QXz Qao.
Import alignment.
Import Qhx QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qwg QLp QQ8 Q3m QVZ Q2T Qwi QxH QcvT QcvX QclV Qclp Qejk QekC Qejl.
Import Qaf QdH Qjz Q3G QaJ Qejd.
Section Words.
Context {Yja:MessageWords}.
  Theorem Ymet input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YE x child ->forall m,Yj u child 112=panSem.Word m ->~YiO u m ->Yfti u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)start v/\ fee_rows msg tx log fence v/\YE x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yay _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjMa input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhp s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YE x child)by(unfold YE;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycn _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YE u child).
{ unfold YE;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YUV(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Ymeo input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhp x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Ymem Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End QekD.
Module QekE.
    Import QVr QWz Qhl.
Import Q33.
Import Q18 QaC Qat.
Import QSA QXk Qfx QbV QcK QUT Qag Qaq QEl QJ QTC QF2 Qwg QQt Qyc.
Import Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qwi QbS QaG Qah QQ QaI Qfx Qyl Qac Qai QJ Qab Qaj QOH QcF QjA QbV Qfp QY QN QG Qae Qbs Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QdD QXz Qao.
Import alignment.
Import Qhx QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qwg QLp QQ8 Q3m QVZ Q2T Qwi QxH QcvT QcvX QclV Qclp QekC Qejl.
Import Qaf QdH Qejk QcxW QcxY Qcxc Qcxd Qyc.
  Import Qjz Q3G QaJ Qejd.
Section Words.
Context {Yja:MessageWords}.
  Theorem Ymeu input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start cut ->reached QG.entry_call start YaA p ->YAA start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAz start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YE x child ->forall m,Yj u child 112=panSem.Word m ->~YiO u m ->Yfti u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start v/\ fee_rows msg tx log fence v/\YE x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(Live:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yay _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjNF input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep Ts)as((LiveS&Fields&FeeN&_&Active) &_&Cells&_).
assert(FeeS:fee_rows msg tx log fence s).
{ split;[exact(proj1 FeeN)|split;[exact(proj2 FeeN)|]].
apply(message_words_keep p s msg);[|exact KeptP].
intros i I;apply Cells;unfold message_offsets in I;cbn in I;intuition lia. }
destruct Open as(Origin&Names&_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjMa input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhp s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YE x child)by(unfold YE;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycn _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YE u child).
{ unfold YE;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YUV(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Ymeo input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhp x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Ymem Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End QekE.
Module QekF.
  Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaI Qfx Qyl Qai QJ Qab QOH QcF QjA QbV Qfp QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 Qad QVZ Q2T QxH QclV Q0w Qclq Qaf Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ Qcxa QcxY QcxW Qcxc Qcxd QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaI Qfx Qyl Qai QJ Qab QOH QcF QjA QbV Qfp QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 Qad QVZ Q2T QxH QclV Q0w Qclq Qaf Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QbV QcK QUT Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaI Qfx Qyl Qai QJ Qab QOH QcF QjA QbV Qfp QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QQt Qad Qwg QVZ Q2T QxH QclV Q0w Qclq Qaf.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ QaJ Qfx QaI QaX QczD QbV.
Import byte.
Import QmG QFC QrB QpX Qdu QdD QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qao QaG Qah QQ Qai QJ Qab QN QG Qad QIx QMD Qch QcK QxH Qaf Qaq QjZ Qkz.
Import SiteTracker Qpv Qjz QbO.
Import QOu QhM Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdD Qaf Qaq QJ QN QCL Qa6p Qa2j QaA3 QdYE QjS QacZ.
Import IRBackCapBuilderShift QJ9 QczD Q3G Qd1V Qcxa QcxW QSh Qch.
Import QdXn QdYF Qejd Qejk Qejl Qejh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
    Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->pairs_ok prologue en.
Proof.
intros C Values.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
  Theorem Ymev input ctxt s0 k(x u z0 p:T)r msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->YbO start(0+1) ->YjQl start(1+1) ->2+1<=clock z0 ->Y9q start x p msg \/Yaoy start x p msg ->reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error -> (forall child m,YE x child ->Yj u child 112=panSem.Word m ->~YiO u m ->Yfti u) ->w2n msg+176<=scratchStart/\ forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->exists child,YE x child/\Yj x child 112=panSem.Word msg/\Yj v msg 96=Yj p msg 96.
Proof.
intros D start U P Seeds Ret2 Late Cases Pro Same Run NoErr Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yay _ _ _ _ Pro)as Tu.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
destruct(Ycn _ _ _ U P)as(U2&P2).
set(W:=(fun i v=>v=Yj p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct Cases as[Launch|Launch].
- assert(Seeds2:YbO start(1+1))by(intros high H;apply Seeds;lia).
destruct Ret2 as(Systems&Txs&Rest&_).
destruct(YjNB input ctxt s0 k 1 x p msg D U2 P2 Systems Txs Rest ltac:(lia)Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9p start(1+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
split.
{ pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@QekE.Ymeu W input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x f D U2 P2 Seeds2 Rp Orders OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above f m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists f;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
- destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc&Mc&Enter&Route).
pose proof(Yay _ _ _ _ PX)as Tpx.
destruct(Yjck input ctxt s0 k 1 p msg child D U2 P2 Ret2 ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Route)))))))))))). }
split.
{ pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@QekD.Ymet W input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x child D U P Seeds Rp OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above child m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists child;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
Qed.
End QekF.
Module QekG.
  Import Qd2 Qan QcvO Qg2 Qai QjA QSD Q49 QlZ QbKe Q19 Qbj QCY QVr QIu QWz Qhl Q33 Q18 QaC Qat Qay QSA QXk Qfx QcK QUT QBT Qaq QEl QJ Qcc QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qcc QlZ Qbj QaG QQ QaI Qdj Qfx Qyl Qac Qai Qbn QJ QaW Qab QOH QcF QjA Qfp QY QN QG Qbs Qba Qyc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvQ QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation initial_dispatch_sites:=(QcvQ.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Theorem Ymew input ctxt s0 k(after last:S)rv frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YD bs)(Ydk(YD bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yj after frame 112=Word msg ->Ydq after frame msg ->YsE after msg bs ->YO2 after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(rv,last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YE depth frame)by(unfold YE;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yd4 frame)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:YsE en msg bs/\Yj en frame 168=Word w/\Yzl en msg w).
{ refine(Yfnq depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yj in*;rewrite Mem;auto.
- unfold Yzl,Yj in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YfnY depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbI Ya0 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd1n depth x frame msg te q(proj1 Md)Cur(Ycm depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YE c frame)by(unfold YE;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbJ _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End QekG.
Module QekH.
  Import Qcjk Qcjm Qxe Qlf Qab Qg2 QaJ Qai QjA QSD QcbB Qbj QVr QWz Qhl Qcb5 Qcb6 QaC Qat Qay QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QEl Qq9 Qfi QgI QJ Qcc QkV Qhk QTC Qvm QF2 Qwg Qcaz QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qcc Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QkV QJ Qab Qaj QOH QcF Qq9 Qfi QjA QbV Qfp QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qao Qg2 QaJ Qai QjA QSD Q19 Qbj Q33 Q18 QaC Qat Qay QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QVr QWz Qhl Q33 Q18 QaC Qat Qay QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QEl Qq9 Qfi QgI QJ Qcc QkV Qhk QTC Qvm QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qcc Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QkV QJ Qab Qaj QOH QcF Qq9 Qfi QjA QbV Qfp QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao QcvR QcvQ Q19 QSh Qckc Qdj Q0w Qcm7 Qcx1.
Open Scope N_scope.
Import QSh QcvS QcvW QcvR Qcjn QcjY Qcjo Q19 QcvQ QQ8 Q3m QLp Q0w Qcm7 Qcwf Qcwm Qcx1 Qcx4 Qcx5 Qcx6.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem Ymex input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya0 depth ->Yx depth=Yx p ->evaluate(Ya0,depth)=(YdK raised v,finish) ->cut<=clock finish ->depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)finish.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time To Entry Body T.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YD bs)(Ydk(YD bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(YkT _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(QekG.Ymew start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p last rv child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as(Sa&Sb).
assert(Sites:YjMX start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child).
{ split.
- intros d Hit;exact(Sa d(reached_trans _ _ _ _ _ _(YsH p)Hit)).
- intros d en Hit;exact(Sb d en(reached_trans _ _ _ _ _ _(YsH p)Hit)). }
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
pose proof(reached_trans _ _ _ _ _ _(YsH p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Order:forall en,reached Ya0 depth YaL en ->YgA en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycn _ _ _ U P)as(Up&Pp).
refine(YuR start p depth en cut child _ M(Qaw.Yab _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(YsH p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Body);pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _(YsH p)To));lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG depth msg)by exact(Yy2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YE depth child)by(unfold YE;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body ltac:(destruct raised;simpl;auto)ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
exact End.
Qed.
End Reads.
End QekH.
Module QekI.
Import QVr QWz Qhl Q33 Q18 QaC Qat QSA QXk Qfx QcK QUT QEl QJ QkV QTC QF2 Qwg QQt Qdw QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QbS QaI Qdj Qfx Qyl Qai QkV QJ Qab Qaj QOH QcF QjA Qfp QN QG Qbs QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QSh QcvS Q19 QQt Qwg QLp QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ Qau Qa7 QaC QaL Qcwe Qcw2 Qcw0 QcxB Qd1G Qcw3 Qcl0 Qclj Qckj QxR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrq Qan Qa3 Qckz Qd1I Qd1J QcdG Qcd8 QEl Qcwf Qdj QkV Qd1K QeY Qy9.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd0r.
Theorem Ymey input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish h last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->QSh.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya0 depth ->Yx depth=Yx p ->evaluate(Ya0,depth)=(YdK raised v,finish) ->cut<=clock finish ->reached YaA p YkN h ->Yl h=Yl finish ->YjXY finish.
Proof.
intros D start U P Rp Open Run Cl To Entry Body Cut Hh Hf.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp&_&_&_&Php&_&HpHi&BsTx&_&_&_&_&BsN&_).
assert(WsN:exists w,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w)).
{ destruct Open as(_&_&_&_& (_& (w&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w;exact Wn. }
destruct WsN as(w&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun a v=>v=memory p a)w bs).
assert(ClearW:@reads_clear W bs tx msg p).
{ intros h0 os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 Pc;destruct Pc. }
assert(BoundsW:forall b len,@read_piece W b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx)by(intros b len Pc;destruct Pc).
pose proof(@ordinary_open_reads W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open ClearW BoundsW)as OpenW.
assert(Kept:@reads_kept W log(@Qcx5.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b len Pc;destruct Pc|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]]. }
destruct(@QekH.Ymex W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish last rv child raised v D U P Rp OpenW Kept Run Cl To Entry Body Cut)as(L0& (Links&Journal) &St&_).
destruct OpenW as(Orders&Origin&Names& (Layout&_) &_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
set(owns:=@Qcx5.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[exact(Sub _ _ I)|right;exact I]).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish L0)as(Live&_).
assert(NamesH:YbC h log)by exact(Names _ _ Hh).
assert(NamesF:YbC finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(Active:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yet finish bs tx msg fence first _ owns(proj1(proj1 Live))Sub).
destruct(Yisu finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Src ltac:(lia)NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YVQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End QekI.
Module QekJ.
Import QVr QWz Qhl Qyc Q33 Q18 QaC Qat QSA QXk Qfx Qaa QcK QUT QEl QJ QkV QTC QF2 Qwg QQt Qdw QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfR QZ QT Qbj Qah QQ QaI Qdj Qfx Qyl Qac Qai QkV QJ Qab Qaj QOH QcF QjA Qfp QY QN QG Qbs Qba Qcu QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qao.
Import alignment.
Import QSh QcvS Q19 QQt QaE Qwg QLp QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcg Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ Qau Qa7 QaC Qaa QbH Qav Qfm Qfa QaL Qcwe Qcw2 Qcw0 QcxB Qd1G Qcw3 Qcl0 Qclj Qckj QxR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrq Qan Qa3 Qckz.
Import Qd1I Qd1J QcdG Qcd8 QEl Qcwf Qdj QkV Qd1K QeY Qy9.
  Import QaEu QRW Qcw2 QcxW QcxY Qcxc Qcxd QcyL QcxT QdB1 Qd6A.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:check_marks[]Ya0=true/\Yg2 Ya0=true/\excludes_site YmN YmT Ya0=true.
Proof. vm_compute;auto. Qed.
  Import Qy9 Qd0r.
Theorem Ymez input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h:S)child v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->YAA start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAz start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->reached preparation p Ya0 depth ->Yx depth=Yx p ->evaluate(Ya0,depth)=(YdK true v,finish) ->cut<=clock finish ->reached YaA p YkN h ->Yl h=Yl finish ->YjXY finish.
Proof.
intros D start U P Rp Orders Open To Entry Body Cut Hh Hf.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(reached_trans _ _ _ _ _ _(YsH p)To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YF6 start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:Qyc.wrapper_packet_origin start cut Ya0 depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Depth))))))). }
destruct(QcxT.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD ltac:(unfold Yj;rewrite MemD;exact Env)ltac:(unfold Yj;rewrite MemD;exact Empty)ltac:(unfold Yj;rewrite MemD;exact Zero) (YI0 p depth msg ltac:(unfold Yj;now rewrite MemD)Place)BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&_&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yaw h)by exact(Ycb finish h Hf Links).
assert(NamesH:YbC h log)by exact(Names _ _ Hh).
assert(NamesF:YbC finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yet finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(Yisu finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YVQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End QekJ.
Module QekK.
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
Import Parameters.
Import QG Qak QQ QY Qgj QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 Qfp Qfx Qdj Qao.
Import Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat Qau Qbs QN QT QJ QG QQ QY QaX Qac QaT Qaw Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ QG QQ QY Qac QaT Qaw Qab QaJ QN1 QZY Qb0z Qmi QxH QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qak.
Import asm.
Import panLang.
Import QhK QbJ QaN QaJ QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import alignment.
Import Qfp Qfx.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Import asm.
Import QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QhK QaI.
Import QbJ.
Import Qbs QN QT QJ QG QQ QY QaX Qac QaT Qaw QaJ Qab Qau Qr3 Qfp Qfx Qat.
Import ffi.
Import QY QaX QaT Qaw.
Import Qab Qau.
Import QKQ QN1.
Import QQ Qac Qat.
Import QaI Qak QhK QbJ QaN QN QT QJ QG Qb11 QcCm QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp.
Import extra.
Import option.
Import list.
Import Qfx.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG QQ Qaw Qab QiG Qat QN QT QaX QjA QJ.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 Qdj QcT8 Qa3 QcH Qb6 Qaw Qfg QcTC QcoH Qcy8 QaX QYQ QI3.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 Qdj QcT8 Qac Qa3 Qaw Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH QbV.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 Qdj QcT8 Qac Qa3 Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH Q5u QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV QcK QUT Qak QEl QJ QF2 Qwg QQt QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaI Qdj Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QcxY QcxW Qcxc Qcxd QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV QcK QUT Qak QEl QJ QF2 Qwg QQt QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaI Qdj Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV QcK QUT Qak QEl QJ QF2 Qwg QQt QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaI Qdj Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QVZ Q2T QxH QclV Q0w Qclq.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ QaJ Qdj Qfx QaI QaX QbV.
Import byte.
Import QmG QFC QrB QpX Qdu Qaw QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QOI Qao QQ Qac QJ Qab QY QN QG QIx QMD QcK QxH QIb QjZ Qkz.
Import SiteTracker Qpv QbO.
Import QOu Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QCL Qa2j QjS QacZ.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN QQ Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 Qdj QcT8 Qac Qa3 QcH Qb6 Qaw Qfg QcTC QcoH Qcy8 QaX QI3.
Import QcTF QcU IRBackCapBuilderShift QJ9.
Import Qejd Qejh Qejj QekF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qd1V Qd0r QdB4 QdnU.
Local Abbreviation undo:=(Yh guestFn_state_restore).
  Theorem Ymf0:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yag sys ->reached Yag sys preparation p ->Yb0 preparation p undo QIy.YIM).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_))E start sys p Top At x r t w Path Mx.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycn QG.entry_call _(0+1)U1 P1)as(U&P).
change(0+1+1)with(1+1)in U,P.
destruct(Meter 0 U1 P1)as((_&Cuts) &_).
destruct(Cuts(N.le_0_l _))as((_&Ret2&_) &_).
change(0+1+1)with(1+1)in Ret2.
destruct(YlWD start sys p(proj1 M)Top At)as(Rp&PP&msg&Cases).
assert(Rq:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Top At).
pose proof(path_mapped _ _ _ _ M Rq)as Mp.
destruct(YlWA p x(proj1 Mp)Path)as(depth&finish&h&exn&Ad&Mem&Raised&Ah&Hf&Xf).
assert(Lf:3<=clock finish)by exact(YkjL 3 s0 k Ya0 depth _ finish E(reached_trans _ _ _ _ _ _ Rq Ad)Raised).
assert(Lp:3<=clock p).
{ pose proof(evaluate_clock _ _ _ _ Raised);pose proof(Yay _ _ _ _ Ad);lia. }
pose proof(reached_trans _ _ _ _ _ _ PP Ah)as Hh.
assert(Live:YjXY finish).
{ destruct Cases as[Made|(child&Route)].
- destruct Made as(o&ls&rt&child&t0&w0&lw&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&Rw).
pose proof Ret2 as(Systems&Txs&Rest&_).
destruct(created_message_opened input ctxt s0 k 1 w0 o t0 p lw ls rt child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&_&_&Entry&Inc&OpenS&_).
pose proof(Y9p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
exact(QekJ.Ymez input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p depth finish h child exn D U P Rp Orders OpenS Ad Mem Raised ltac:(lia)Hh Hf).
- destruct(Yjck input ctxt s0 k 1 p msg child D U P Ret2 ltac:(lia)Route)as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
destruct(evaluate(YaA,p))as[rv last]eqn:Run.
pose proof(YkjL 3 s0 k YaA p rv last E Rp Run)as Ll.
exact(QekI.Ymey input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish h last rv child true exn D U1 P1 Rp OpenS Run ltac:(lia)Ad Mem Raised ltac:(lia)Hh Hf). }
refine(QdLy.live_entry_credit finish x _ Live(eq_trans Xf Hf)r t w).
change(mapped(Yl finish));rewrite<-Hf,<-Xf;exact Mx.
Qed.
Theorem Ymf1:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yag sys ->reached Yag sys preparation p ->Yb0 preparation p undo QIy.YIM).
Proof.
refine(YWA 3 _ _ Ymf0 _).
intros input ctxt s0 k C B start sys p Hs Hp x r t w At M Run N W.
pose proof(YZc _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs(reached_trans _ _ _ _ _ _ Hp At)))as Cs.
refine(B(raised 3 sys)(raised 3 p)(YxH 3 _ _ _ _ Hs)(YxH 3 _ _ _ _ Hp)(raised 3 x)r(raised 3 t)w(YxH 3 _ _ _ _ At)M(YCv 3 _ _ _ _ Run N)N _).
rewrite(Y1Z _ 3 undo x Cs);exact W.
Qed.
End QekK.
Module QekL.
  Import Qbs QaI Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Import Parameters.
Import QG Qak QY Qgj QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ QgU QaJ QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QmW Qfp Qfx QaG Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb QdD Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat QZ Qau Qbs QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ Qag QG QY Qac QaT Qaw Qab QaJ QN1 Qb0z Qmi QxH QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qcf QaI QG Qak.
Import asm.
Import panLang.
Import Qaf QhK QbJ QaN QaJ QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import QmW Qfp Qfx Qcf.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG.
Import asm.
Import QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QhK QaI.
Import QbJ.
Import Qcf.
Import Qaa Qbs QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaJ Qab Qau Qr3 QmW Qfp Qfx Qat.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qau.
Import QKQ QN1.
Import Qag Qac Qat.
Import Qcf QaI Qak QhK QbJ QaN QN QT QJ Qaf QG Qb11 QcCm QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qcf.
Import extra.
Import option.
Import list.
Import QZ QmW Qfx.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG Qaw Qab QZ QiG Qat QN QT QaX QjA QJ Qaf Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 QfS QcH Qb6 Qaw Qfg QAu QcTC QcoH Qcy8 QaX QYQ QI3 Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 QcT8 Qac Qa3 QfS Qaw Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH QbV QAu.
Import Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 QcT8 Qac Qa3 QfS Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH QAu Q5u QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QcxY QcxW Qcxc QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ QaJ Qfx QaI QaX QczD QbV.
Import byte.
Import QmG QFC QrB QpX Qdu Qaw QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qaa Qao QaG Qac QJ Qab QY QN QG QIx QMD Qag QcK QxH Qaf QIb QjZ Qkz.
Import SiteTracker Qpv Qjz QbO.
Import QOu Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdD Qaf QJ QN Qak QCL Qa2j QdYE Qkp QjS QacZ Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 QcT8 Qac Qa3 QfS QcH Qb6 Qaw Qfg QAu QcTC QcoH Qcy8 QaX QI3.
Import QcTF QcU IRBackCapBuilderShift QJ9 QczD Q3G QmW.
Import QdYF Qejd QdnT Qejh Qejj QekF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Theorem Ymf2:covered_starts(fun _ _ s0 k=>fst(evaluate(QG.entry_call,set_clock k s0))<>Some panSem.Error).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
rewrite Run;cbn[fst];intros ->;exact Good.
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yag sys ->reached Yag sys Yce x ->reached Yce x Yia entry ->Yl entry=Yl x ->pairs_ok Yia entry).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YeR(Yae _ _ Ymes Ymf2))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycn QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yay _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(start_pairs entry(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(YkjL 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yay _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMA panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(Yiv _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiPU input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YE x child ->Yj u child 112=panSem.Word m ->~YiO u m ->Yfti u).
{ intros child m Ac Hm Busy;unfold YE in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(Ymen input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjQm _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(YlW0 start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(Ymev input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YSU input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yj p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yj;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YE in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yj u q i=Yj x q i)by(intros;unfold Yj;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(Ymep input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yj v ev' i=Yj x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yj;apply Kept;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yj x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybk in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End QekL.
Module QekM.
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
Import Parameters.
Import QG Qak Qgj QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 Qfp Qfx Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat Qau Qbs QN QT QJ QG QaX QaT Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ QG QaT Qab QN1 QZY Qb0z Qmi QxH QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import panLang.
Import QhK QbJ QaN QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfp Qfx Qcf.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG.
Import asm.
Import QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhK QaI.
Import QbJ.
Import Qcf.
Import Qbs QN QT QJ QG QaX QaT Qab Qau Qr3 Qfp Qfx Qat.
Import ffi.
Import QaX QaT.
Import Qab Qau.
Import QKQ QN1.
Import Qat.
Import Qcf QaI Qak QhK QbJ QaN QN QT QJ QG Qb11 QcCm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qcf.
Import extra.
Import option.
Import list.
Import Qfx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG Qab QiG Qat QN QT QaX QjA QJ.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QYQ QI3.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcN.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcN Q5u QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QcxY QcxW Qcxc QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QVZ Q2T QxH QclV Q0w Qclq.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ Qfx QaI QaX.
Import byte.
Import QmG QFC QrB QpX Qdu QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QOI Qao QJ Qab QN QG QIx QMD QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import QOu Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QCL Qa2j QdYE QjS QacZ.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3.
Import QcTF QcU IRBackCapBuilderShift QJ9.
Import QdYF Qejd Qejh Qejj QekF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Import QekL.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yag sys ->reached Yag sys Yce s ->reached Yce s Yia en ->Yl en=Yl s ->pairs_ok Yia en).
Proof.
refine(YWA 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(YxH 3 _ _ _ _ H1)(YxH 3 _ _ _ _ H2)(YxH 3 _ _ _ _ H3)Same(raised 3 e)(YxH 3 _ _ _ _ Re)).
Qed.
End QekM.
Module QekN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP Qgl QaN QJ Qab Qw9 QiG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qtm Qmi QzZ Qaw QMq QSE Que.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QN QaN QcU QJ Qab Qaw Qtm Q7A QHI QBQ Que Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcO Qdq Qfe QcH Qb6 QdPT QdOn QdOo QdOm QdOr QeaK QcL QfM QdPH Qki Qgr QdPO QbX QGY QdPU QdSY QdW0 QdW1 QdWj QdWl Qwz QdWt QdWv QdqI Qu7 QdX9 QdW7 QOK Qej6 Qeaw QebG QebI QebJ QejC QebT Qdnc QdpA QejR QdVd QejX QejT Qebd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QcH Qb6 QdJS QcO.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Theorem warm_tx_paid:Yjq YCP YCf ->YHH ->YAy both_rate YdM both_iteration_flat.
Proof.
intros G Bl;assert(D:YktV)by(refine(Ybn _ _ _(YktS YcE YeR));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _(Yae _ _ Ygi YcE)Yltu) (Yltt YcE YeR))(Yae _ _(YksY G Bl)(Yae _ _(Yae _ _ covered_row_counts Qeb7.YltO)(Yae _ _(Yae _ _ covered_receipt(Yae _ _ QdXd.state_restore_covered(Yae _ _ Qdnk.YlWr(Yae _ _ QekK.Ymf1 QekM.transaction_pairs))))(Yae _ _(transaction_merge_work YcE YeR)(Yae _ _(low_heap_at YcE YeR band_tx_rate ltac:(vm_compute;discriminate))(Yae _ _(Yae _ _(transaction_merge_delta YcE YeR)D)(Yae _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup&Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yab _ _ _ Setup)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(Yla5 credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(YmeK _ M B U P) (fun x R=>YkV5 _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx(Destroy x Rx) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YdX 1 z)(Yju 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YdX 1 z)(Yju 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
Print warm_tx_bound.
End QekN.
Module QekO.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qax QQ QaP Qad Qae QJ Qaf QY QG QaS QaT Qcg Qaq QbH Qav Qlq Qke QfT QbX Qcj Qfm Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 Qdn QoF QdJT QebY QiY Qfa.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=> (bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")) || (bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")) || ((bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new")) |_=>false end.
Lemma hot_tables:forallb(YaG hot YmP)(functions guestAst)=true/\ forallb(YaG hot YjP)(functions guestAst)=true/\ excludes_site hot YjP Ygu=true/\ forallb(YaG hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:check_marks[]p=true ->Yg2 p=true ->excludes_site YmN YmT p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YluT _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaK low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdQ p s low 0).
{ apply(YbdT p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdM p s lower(Ylb low)C(Y10 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(YbdM p s 0(Ylb low)C(Y10 p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaK low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:Y7 u).
{ refine(Yld hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yn u ptr)in Ptr.
assert(hp=ptr)by(unfold Yn in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
Import QdA Qkl Qag.
Definition Ymf3(_:funname):bool:=false.
Lemma Ymf4:keeps_key(strlit "heap_ptr")Ymf3(Yh guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ymf5:forallb(Qag.entry_ok(strlit "heap_ptr")Ymf3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yac p(n2w 176)) /\w2n p+176<=w2n(Yac p(n2w 176)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YML in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymf4 as Sf;pose proof Ymf5 as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 176:word 64))with 176 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcU empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
Lemma Ymf6 {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yac p(n2w 200)) /\w2n p+200<=w2n(Yac p(n2w 200)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YML in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymf4 as Sf;pose proof Ymf5 as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yap _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 200:word 64))with 200 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcU empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 200)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 200))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
End QekO.
Module QekP.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT Qax QQ QaP Qad Qae QJ Qaf QG QaT Qke Qcr QbX Qol Qac QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 QdJT QebY QiY Qeba QekO.
Lemma Ymf7 {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "te")One(strlit "te_new")[]q)s ->evaluate(DecCall(strlit "te")One(strlit "te_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+200<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Ymf6 en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yac h(n2w 200));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Lemma Ymf8 {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "m")One(strlit "msg_new")[]q)s ->evaluate(DecCall(strlit "m")One(strlit "msg_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+176<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(msg_new_heap en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yac h(n2w 176));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Definition Ymf9:=Eval vm_compute in match prefix_target hot[] (Ydm false)with Some p=>p|_=>panLang.Skip end.
Definition YmfA:=match Ymf9 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YmfB:=Eval vm_compute in match prefix_target hot[]YmfA with Some p=>p|_=>panLang.Skip end.
Definition YmfC:=match YmfB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YmfD:=Eval vm_compute in match prefix_target hot[]YmfC with Some p=>p|_=>panLang.Skip end.
Definition YmfE:=match YmfD with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]YmfE with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Ydm false)s ->heap_at s h ->evaluate(Ydm false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+6344<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydm false)s t h ret Ymf9 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(e0&f0&p0&R0&H0&L0&E0&G0).
destruct(Ymf7 _ _ e0 f0 YmfA ret p0(path_mapped _ _ _ _ M R0)H0 R0 E0)as(e1&f1&p1&R1&H1&L1&E1&G1).
destruct(next_hot start M B U P YmfA e1 f1 p1 ret YmfB ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R1 H1 E1)as(e2&f2&p2&R2&H2&L2&E2&G2).
destruct(Ymf8 _ _ e2 f2 YmfC ret p2(path_mapped _ _ _ _ M R2)H2 R2 E2)as(e3&f3&p3&R3&H3&L3&E3&G3).
destruct(next_hot start M B U P YmfC e3 f3 p3 ret YmfD ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R3 H3 E3)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YluU _ _ a ta(strlit "aa")20 24 32 YmfE ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P YmfE b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YluU _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(YhV key_rest d td(w2n hd)ret(YJ _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite G0,G1,G2,G3,Ga,Gb,Gc,Gd;exact Ptr|].
change(Yav 24 32)with 4248 in Lb;change(Yav 56 8)with 1720 in Ld;lia.
Qed.
End QekP.
Module QekQ.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad Qae QJ QY QG Qbl QaT QaD Qke QbX Qak Qol Qac Qas QdJS QaEw QhS QaA Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJT QekP QDM.
Definition YmfF:=28344.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yag s ->mapped s ->YaH s h fp sp ->YbA h fp sp ->evaluate(Yag,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+YmfF<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc0.fresh_tx_call(Ydm false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Qc0.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydi s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVG in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVH en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkV6 fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold YmfF;lia].
Qed.
Definition row_bytes:=28744.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdM st ->evaluate(YdM,st)=(None,u) ->sourceBase<=YSB st/\YSB st+row_bytes<=YSB u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVF start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(YaD YF YdM st)as(k&W).
destruct(Yahi st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycpo decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV5 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVI _ _ Ph),(YkVI _ _ Hu);split;[exact Low|change(w2n h1+28344<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSB s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSB s ->YSB s+row_bytes<=YSB u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSB u)1 28744)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End QekQ.
Module QekR.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT Qke QbX QaEw QhS Qap Qab Qai Qko.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT Qc6 QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qebg QdJT Qebc QekQ QecI Qdcw Qdcq.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlLX start s ->I s 400000000) /\ (forall s t fuel,YlLX start s ->I s fuel ->reached QG.entry_call start YdM(dec_clock s) ->evaluate(YdM,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8171+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM flat -> (forall s u,reached QG.entry_call start YdM s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->Yeh C s YdM(fixed+rate*u)) ->live_debits start debit ->YbF C QG.entry_call start Yen(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvY C QG.entry_call start tx_guard YdM(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEU YdM eq_refl _ _ Step).
- pose proof(YlLg _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YF(While tx_guard YdM))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YF(While tx_guard YdM))with 4 in X.
destruct(YluY input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8171).
{ unfold heap_rank,row_bytes;rewrite(YkVI s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28744);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End QekR.
Module QekS.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT Qaw Qke QbX Qb6 QcH QaEw QhS Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO QX9 QdJ8 QdJ9 Qdq Qgr QaR QbY QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QecI QekR QcN QcO Qdq Qaw QcH Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdM s ->evaluate(YdM,s)=(None,t) ->mapped s ->has_heap s ->Yeh C s YdM b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)YdM flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)Yen(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdM,s)=(None,t))D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QekS.
Module QekT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QrR QoU QdJk QdJl QdJR QdJj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWP.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>YlAG c|_=>0 end.
Definition log_base:N:=Y23+3700.
Definition log_next(c:panSem.v 64)(l:env)(_:world)(j:N):Prop:=exists d,assoc cap_key l=Some d/\ j+YUX*potential d<=log_base+YUX*potential c.
Local Opaque YUX Y23.
Lemma log_go(c len:panSem.v 64)w:goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YW2,YS5,YkYW,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkYa in*;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in*;lia).
all:lazymatch goal with H:YlAI[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_|- _=>cbn[YlAI]in H;pose proof(YlAH c n H G)as Step;pose proof(N.mul_le_mono_l(N.succ(YlAG(c*n2w 2+n2w 1024)%w)) (YlAG c)YUX ltac:(lia))as Less;rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in*;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->source_work YF log_row s=Some j ->exists d,has_cap t d/\ j+YUX*potential d<=log_base+YUX*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YNT s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(YdD x cap_key)as[->|].
- injection D as<-;exact(A u U).
- destruct(YdD x(strlit "dep_n"))as[->|];[injection D as<-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End QekT.
Module QekU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy QhI.
Import QO9 Qap.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ Qfy QdW QsF QrR QoU QdJl QdJR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QekT QdWU QdWX.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition balance {F}(s:state 64 F):=YUX*potential(value_at s).
Lemma found {F} (s:state 64 F):has_cap s(value_at s).
Proof. intros x H;unfold value_at;now rewrite H. Qed.
Lemma credit_le {F} (s:state 64 F)c:has_cap s c->balance s<=YUX*potential c.
Proof.
intros A;unfold balance,value_at;apply N.mul_le_mono_l.
destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ H);lia|apply N.le_0_l].
Qed.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YF p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte:Ya9g log_row=Some(byte,indexed_address base key scale) ->nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->0<stride*scale<=32 ->let cost:=YF(While guard log_row)in @carries F(While guard log_row) (cost+YkYb+(cost+log_base)*YjW(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y3q base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YUX*potential c).
assert(bound:h+left r t<=cost+YkYb+fuel s(value_at s)).
{ eapply(YlAY YF guard log_row(fun st k=>mapped st/\exists c,has_cap st c/\ k=fuel st c)YkYb balance); [intros st z[_[c[A ->]]];unfold fuel;pose proof(credit_le _ _ A);lia| |split;[exact M|exists(value_at s);split;[apply found|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YkYc F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(QdWX.no_brk log_row eq_refl _ _ B)].
all:destruct(Ya9h _ _ _ _ _ _ read B ltac:(auto))as[val V];destruct(Ya7L _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7J _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhZ _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhZ _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhZ _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,Y3q;rewrite(Yvc _ _ _ _ _ scale p' i'),Ya9i.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya25;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YI _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
unfold balance;unfold fuel in bound;assert(S:rank s<=YjW(stride*scale)).
{ unfold rank,Y3q.
unfold YjW;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yxg;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End QekU.
Module QekV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy.
Import Qap.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ Qfy QdW QsF QrR QoU QdJl QdJR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QekT QekU.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key -> @carries F q n -> @carries F(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Ne Q s r t k M E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;cbn[left];lia].
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE in P. destruct(decide _)in P;[congruence|].
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->@carries F(Assign Local x e)(YF(Assign Local x e)).
Proof.
intros N s r t k M E Nt W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;cbn[left];try lia.
unfold balance,value_at;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|lia].
Qed.
Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ _ M L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in*;lia.
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YI _ _ _ _ L M)E Nt Hw).
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkYb+(4+log_base)*YjW 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.
Theorem row_fee F:@carries F YW2(100+log_extra).
Proof.
assert(P:exists x,@carries F YW2 x/\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End QekV.
Module QekW.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qap.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QrR QoU QdJl QdJR QdKN.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QekT QdWP QekU QekV QdWN.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*31457280+YUX*37.
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=31457280 ->YlAD n s i ->mapped s ->evaluate(YS5,s)=(r,t) ->r<>Some TimeOut ->source_work YF YS5 s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YF(While YkYX YW2)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(YkcP YF YkYX YW2(fun st k=>mapped st/\ exists j,YlAD n st j/\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map&x&Ix& ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhZ(strlit "i")YW2 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(YlAE st u n x v _ Small Ix G nz B ltac:(auto))as Next;pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);rewrite N.mul_add_distr_l,N.mul_1_r in L0;exists(fuel u(x+1));unfold fuel;fold cost;rewrite<-L0;split;[lia|split;[exact(conj(YI _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,YlAG;destruct(value_at s)as[[m]| |];lia).
unfold fuel,balance in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*31457280+YUX*37);nia.
Qed.
Print receipt_extra.
End QekW.
Module QekX.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT Qke QaEw QhS Qab QfA Qwh Qzn Qxd Q0x.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork.
Import Qv2 Qa3 Qe7 QdIq QfV.
Import string.
Import Qxz QSX QdIw QdIx Qgr QdJ8.
Import QrT QcL QfM QdIy QsF QoU QdJl.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJn QekW QBR QyA.
Definition layer0:=(strlit "record_pre_state_read",price_of refreshed guestFn_record_pre_state_read)::refreshed.
Definition layer1:=(strlit "get_pre_state_account_optional",price_of layer0 guestFn_get_pre_state_account_optional)::layer0.
Definition layer2:=(strlit "get_account_optional",price_of layer1 guestFn_get_account_optional)::layer1.
Definition layer3:=(strlit "get_account",price_of layer2 guestFn_get_account)::layer2.
Definition nodes:=(strlit "nodedb_lookup",price_of layer3 guestFn_nodedb_lookup)::layer3.
Definition code_db:=(strlit "ws_get_code",price_of nodes guestFn_ws_get_code)::nodes.
Definition keyed:=(strlit "sk_make",price_of code_db guestFn_sk_make)::code_db.
Definition layer4:=(strlit "get_code",price_of keyed guestFn_get_code)::keyed.
Definition layer5:=(strlit "ext_code_of",price_of layer4 guestFn_ext_code_of)::layer4.
Definition layers:=Eval vm_compute in List.firstn 9 layer5.
Definition recent:=layers++refreshed.
Lemma YmfG:Y2Z recent.
Proof. apply Ykb8;[exact account_prices_ok|vm_compute;reflexivity]. Qed.
Definition YmfH s:=rate_quote(YmK(over recent)2) (over recent) (Ybu[(strlit "process_unchecked_system_transaction",s);(strlit "alloc",84)])100%nat(Yh guestFn_process_checked_system_transaction).
Eval vm_compute in List.map snd layers.
Eval vm_compute in YmfH 0.
Local Opaque QekW.receipt_extra YmK YSz.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Yik root start(over recent).
Theorem checked_paid s c:YbF C root start(Yh guestFn_process_unchecked_system_transaction)s ->YmfH s=Some c ->YbF C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkYo C root start _ _ _ _ _ _ YkPa(YkYo C root start _ _ _ _ _ _ QB1.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkUr C _ _ _ root start(fun p n H=>YUn _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
End Price.
End QekX.
Module QekY.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT Qke QbX Qcj Qas QaEw QhS Qap Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 QdJT QebY QiY QebZ Qeba QcL QejT QejS QejU.
Definition YmfI {F} root(start:state 64 F):=forall p s,QekO.hot p=true ->reached root start p s ->Y7 s.
Lemma YmfJ {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YmfI QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct QekO.hot_tables as(A1&A2&A3&A4).
refine(Yld QekO.hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Definition YmfK k sh f args(q:prog 64):option N:=match args with| []=>if bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")then Some 200 else if bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")then Some 176 else YmeN k sh f args q|_=>YmeN k sh f args q end.
Lemma YmfL {F} C root(start:state 64 F)k sh f args q a b d:YmfI root start ->YmfK k sh f args q=Some d -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Yb0 root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->YbF C root start q b ->YbF C root start(DecCall k sh f args q) (YF(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G.
assert(W:QejT.YmeJ root start).
{ intros p u A B;apply(S p u);[|exact B].
destruct p;try discriminate A;cbn[QekO.hot];apply Bool.orb_true_iff;right;exact A. }
destruct args as[|x xs];[|exact(YmeO C root start _ _ _ _ _ _ _ _ W G)].
unfold YmfK in G.
destruct(bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new"))%bool eqn:B0.
{ apply Bool.andb_true_iff in B0 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply YmeI;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(QekO.Ymf6 en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Yv7 z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Yv7 s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
destruct(bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new"))%bool eqn:B1.
{ apply Bool.andb_true_iff in B1 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply YmeI;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(QekO.msg_new_heap en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Yv7 z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Yv7 s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
exact(YmeO C root start _ _ _ _ _ _ _ _ W G).
Qed.
End QekY.
Module QekZ.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qak Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QQ QdP QG5 QAZ QgA QyY Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QY QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qdq Qfe Qa3 Qdu QcL Qtw.
Import Qtw.
Open Scope N_scope.
Import ListNotations.
Import Qn9 QI3 QNJ Qfg Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QLq QdUS QH1 Qdax Qdlm.
Import Qeen QbX Qa4.
Theorem live_frames_last five rate cheap dear deposit last terminal paired middle kill opening high made clean:cheap<=dear ->five<=dear*5 ->paired+deposit<=dear*44998 ->Qeex.poor_round_fee<=cheap ->N.max middle(N.max cheap opening+deposit)<=dear*98 ->high<=dear*98 ->made<=dear*10998 ->made+deposit<=dear*11000 ->clean+last<=deposit ->opening<=middle ->kill<=dear*4998 ->covered_starts(fun _ _ s0 k=>Qef6.focused_split QG.entry_call(set_clock k s0)rate paired kill opening) ->covered_starts(fun _ _ s0 k=>QehH.read_split QG.entry_call(set_clock k s0)rate middle) ->covered_starts(fun _ _ s0 k=>QehG.poor_split QG.entry_call(set_clock k s0)rate Qeex.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qeex.poor_split QG.entry_call(set_clock k s0)rate Qeex.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qeey.Ymac QG.entry_call(set_clock k s0)rate Qeex.poor_round_fee) ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Qef5.Ymb0 5 Qef5.self_codes QG.entry_call start rate Qeex.poor_round_fee/\Qef5.Ymb0 30 Qef5.Ymaw QG.entry_call start rate Qeex.poor_round_fee/\Qef5.Ymb0 3 Qef5.Ymav QG.entry_call start rate Qeex.poor_round_fee) ->cleanup_bound rate clean ->139+Qdmw.create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>Qdlm.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qdlm.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qdlm.hash_split QG.entry_call(set_clock k s0)rate cheap) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR terminal) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Qak.Yag sys ->Qeek.Yma4 Qak.Yag sys rate high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Qak.Yag sys ->Qdlm.whole_split Qak.Yag sys rate made) ->covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdM row ->evaluate(YdM,row)=(None,fin) ->reached YdM row Yag sys ->YbF rate Yag sys(Yh guestFn_run_frames) (YlGY terminal Yxd(dear*(Yxd+98)+last))).
Proof.
intros Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Q9 Q10 Med Read Light Few Thin Tiny Cl Cc Old Hash Split Dear Done Create.
refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi(Yae _ _(Yae _ _ Split(Yae _ _ Hash Old)) (Yae _ _(Yae _ _(Yae _ _ Med(Yae _ _ Read Light)) (Yae _ _ Few(Yae _ _ Thin Tiny)))Cl)))(Yae _ _(Yae _ _(Yae _ _ Dear(Yae _ _ Done Create))Yl2D) (Yae _ _ YcE(YkfU _ 3(Yae _ _ YcE YeR)))))).
intros input ctxt s0 k((D& (Rounds&HashRows&OldRows) & ((Medium&Rs&Ls) &Spare&Scant&Shorts) &Clean) & ((Row&Fin&Make) &Fund) &Facts&Late&Meter&_)row fin sys Root Run0 Site.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Top.
unfold start_setup in D;unfold Ye7 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkfT input ctxt s0(k+3)D Meter Checked)as Prem.
assert(OnRow:YbF rate Yag sys YR terminal).
{ intros a R Ma Ha.
destruct(YmaA row fin a(eq_trans(Ymf _ _ _ _ Root)(proj1 Map0))Run0(reached_trans _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(reached_trans _ _ _ _ _ _ Top R)Y Ma Ha). }
refine(YlGZ _ _(money dear deposit last)terminal rate _ _ OnRow _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QehH.Ymb5 input ctxt s0 k sys rate cheap five paired middle kill opening high made clean dear deposit last D Top Prem Pay Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Rounds HashRows OldRows Cc Q9 Q10 Medium Rs Ls Spare Scant Shorts _ _ _ s u n p j R).
+intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+exact(Fin sys Top).
+exact(Make sys Top).
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
pose proof(YEp h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite<-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(Yxd+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End QekZ.
Module Qeka.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qak Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QgA Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 Qki Qdu Qc6 QcL QpF.
Open Scope N_scope.
Import ListNotations.
Import QsT QtJ QGY QI3 QNJ Qfg Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Quh QOK Qxu Qdax.
Import Qeem QbX.
Definition small_round:=Eval vm_compute in N.max QdlS.push_price((Qeep.span_price+2)/3).
  Definition last_round:N:=0.
Definition frame_deposit:=Eval vm_compute in QehV.tansy_cleanup_price+last_round.
Print last_round. Print frame_deposit.
Definition read_fee:=Eval vm_compute in N.max Qehj.short_price Qeht.opening_price.
Definition paired_fee:=Eval vm_compute in(Qeij.pair_bound+frame_deposit+44997)/44998.
Print paired_fee.
Definition unit_fee:=Eval vm_compute in N.max paired_fee(N.max(N.max((Qeht.focal_price+4997)/4998) (N.max small_round((Qeha.five_fee+4)/5))) (N.max((N.max read_fee(N.max small_round Qeht.opening_price+frame_deposit)+97)/98) (N.max((Qeek.Yma3+97)/98) ((QehQ.whole_price+frame_deposit+10997)/10998)))).
Lemma expanded:YjJ Yfe ->covered_starts(fun _ _ s0 k=>Qdlm.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _(Qeet.span_rounds G) (QdmH.cheap_rounds G))).
intros input ctxt s0 k(Rows&Quick);split.
2:{ assert(Q:QdlS.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:Qeep.span_price<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Print small_round.
Print unit_fee.
Definition joint_frames_total:=Eval vm_compute in YlGY QehZ.YmcI Yxd(unit_fee*(Yxd+98)+last_round).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdM row ->evaluate(YdM,row)=(None,fin) ->reached YdM row Yag sys ->YbF lean_rate Yag sys(Yh guestFn_run_frames)joint_frames_total).
Lemma read_hold:QddO.first_heads_code ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>QehH.read_split QG.entry_call(set_clock k s0)lean_rate read_fee).
Proof.
intros First G;refine(Ybn _ _ _(Qehp.short_price_given First Ywz G)).
assert(Le:Qehj.short_price<=read_fee)by(vm_compute;discriminate).
intros input ctxt s0 k R s t j b i At M H Run W NC Nd Tags Op.
exact(N.le_trans _ _ _(R s t j b i At M H Run W NC Nd Tags Op) (proj1(N.add_le_mono_r _ _ _)Le)).
Qed.
Theorem joint_frames:QddO.first_heads_code ->YjJ Yfe ->joint_frames_paid.
Proof.
intros First G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdM row ->evaluate(YdM,row)=(None,fin) ->reached YdM row Yag sys ->YbF lean_rate Yag sys(Yh guestFn_run_frames) (YlGY QehZ.YmcI Yxd(unit_fee*(Yxd+98)+last_round)))).
refine(QekZ.live_frames_last Qeha.five_fee lean_rate small_round unit_fee frame_deposit last_round QehZ.YmcI Qeij.pair_bound read_fee Qeht.focal_price Qeht.opening_price Qeek.Yma3 QehQ.whole_price QehV.tansy_cleanup_price _ _ _ _ _ _ _ _ _ _ _(Qeij.lower_split_given First Ywz G) (read_hold First G) (Qeil.poor_split_rounds Ywz G) (Qeex.poor_split_rounds Ywz G) (Qeey.Ymad Ywz G) (Qef5.Ymb1 Ywz G) (QehV.tansy_cleanup_paid Ywz G)_(Qeha.selfish G) (Qeha.hashed G) (expanded G) (QehZ.YmcK First Ywz G) (Qeek.Yma7 Ywz G) (QehQ.Ymby Ywz G));vm_compute;try discriminate.
all:match goal with|- ?g=>idtac g end.
Qed.
  Theorem joint_frames_hold:QddO.first_heads_code ->Yjq YCP YCf ->YHH ->joint_frames_paid.
Proof. intros First A C;exact(joint_frames First(Ykhz(Y2T YR _ _ A)C)). Qed.
Print joint_frames_total.
Print Qeha.five_fee.
End Qeka.
Module Qekb.
Import byte.
Import QmG QFC QrB QpX Qdu QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QOI Qao QQ QJ Qab QN QIx QMD QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import QOu Qjl.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QCL Qa6p Qa2j QacZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkz QJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtm Qmi QzZ QMq QSE Que.
Import Lia.
Import Ast HostMemory.
Import QN QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QaT Qau Qat Qab ProtectedGlobal QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOn QdOo QdOm QdOr Qki QkB Qgr QbX QdPU QdSY QT QQ QN QbY QJ Qe3 QcL QdPH Qjf.
Import QdcJ QdW1 QI3 QdYE QdYF QdXn QaI Qfp QN.
Import panSem.
Import Qdnf SiteTracker QCL Qa5 FrameIterationWork QdN2.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Definition YmfM:=Eval vm_compute in Qden.few_pre.
Print YmfM.
Lemma YmfN {F} (s:state 64 F):List.Forall(Ya9 run_body s)Qki.Yfe ->QdXn.frame_values s ->mapped s ->has_heap s ->Yeh Qxu.lean_rate s run_body YmfM.
Proof.
intros G V M H.
refine(Qden.few_precompile_paid run_body s G _ s(reached_root _ _)M H).
split;[split|].
- intros g e At Me;destruct g.
+exact(QdZ9.G1.route_msm s(proj1 M)V e At).
+exact(QdZ9.G2.route_msm s(proj1 M)V e At).
- intros e At Me;exact(QdYT.route_pairs s(proj1 M)V e At).
- intros e At Me;exact(QdYE.route_pairs s(proj1 M)V e At).
Qed.
End Qekb.
Module Qekc.
Import byte.
Import Qaj QmG QFC QrB QpX Qdu Qav QaV QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qao QQ QJ Qab QY QN QG Qra QIx QMD Qch QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import Qw0 QOc QOu QhM Qjl.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj QJ QN Qak QCL Qa6p Qa2j QacZ Qbo QbE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkz QJ Qaj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qak Qw9 QiG.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qtm Qmi QzZ QMq QaV QSE Que QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QZ QaN QcU Qak QJ Qab Qtm Q7A QHI QBQ Que Qun Qfg.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QG QaT Qau Qat QZ Qab ProtectedGlobal Qaj QaN QD1 QHG QiG SiteTracker QbJ Qdc Qp8 Qw9 Qlf QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S Qaz QavO Qavb Qa7 Qhl Qc4 QbE Qbo QgU Qfq QWH QiY QcGC Qro QaR.
Import Qav QaX Q5u QVQ Qb13 QaV QdOn QdOo QdOm QdOr QdOq QkB Qgr Qak QbX QdPU QdSY QT QQ QN QbY QJ QY Qe3 QcL QfM QdPH Qjf.
Import QdcJ QdW1 QI3 QdYE QdYF QdXn Qcf QaI Qfp QN QdnU.
Import panSem.
Import Qdnd Qdne Qdnf Qkm SiteTracker Qw0 QCL Qa5 FrameIterationWork QdN2.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Definition YmfO:mlstring*N:=(strlit "run_precompile",Qekb.YmfM).
Definition YmfP:=[strlit "frame_prologue";strlit "frame_start"].
Definition YmfQ base seed:=match way_rows(YiL base) (YmfO::seed)YmfP with|Some l=>YlWG(YiL base)l start_call|None=>None end.
Definition skip_row:mlstring*N:=(strlit "run_precompile",0).
Definition lean_quote base seed:=match way_rows(YiL(skip_row::base))seed[strlit "frame_prologue";strlit "frame_start"]with|Some l=>YlWG(YiL(skip_row::base))l start_call|None=>None end.
Definition tail_quote base n:=YlWG(YiL base) [(strlit "run_frames",n)]YpA.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma most_some a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(YmfQ base seed) (tail_quote base(YlWX terminal))) (plus(lean_quote base seed) (YlWG(YiL base)seed YpA))).
  Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition driver_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition no_driver f:=negb(in_list driver_users f).
Example driver_closed:forallb(YaG driver_mark no_driver)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark no_driver p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma driver_once {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya4 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(YfB _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaS driver_mark no_driver driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached YpA u driver e ->Yx e=Yx u.
Proof.
intros C R;destruct(Ykq driver_mark(named[strlit "run_frames"])no_driver driver_closed YpA u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply YlWf in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(Yew _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Ygf _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qch.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(driver_once(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yx t=Yx s ->YmV s ->YmV t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yj in*;rewrite M,Gl;auto. Qed.
Theorem call_stops {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->YmV u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply YlWf in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=Yia)as ->by(rewrite(Qch.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(YlWj _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(YlWk z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YIt Ybu YiL.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yi -> (forall en,reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYv.pairs_ok(Yh guestFn_frame_start)en) ->forall u,reached start_call s run_body u ->QdXn.frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Yce s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 -> (forall e,reached root x run_body e ->QdXn.frame_values e ->mapped e ->has_heap e ->Yeh C e run_body Qekb.YmfM) ->YbF C root x YR terminal ->reached root x Yce s ->mapped s ->has_heap s ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) -> (forall en,reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYv.pairs_ok(Yh guestFn_frame_start)en) ->split_quote base seed terminal=Some b ->Yeh C s Yce b.
Proof.
intros Top Once Fund Dear Rs Ms Hs G R Pairs Qb.
pose proof(Yz1 root x base G)as E.
unfold split_quote in Qb;apply YgF in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply YgF in Q1 as(f&d&Qf&Qd& ->);apply YgF in Q2 as(l&w&Ql&Qw& ->).
change Yce with(Seq start_call YpA)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->Yeh C s(Seq start_call YpA)n ->Yeh C s(Seq start_call YpA)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(YlWT C s start_call YpA f d Ms Hs _ _).
+pose proof(Yz1 _ _ _(YlWS _ _ _ _ _ As G))as Es.
unfold YmfQ in Qf;destruct(way_rows _ _ YmfP)as[l1|]eqn:Q3;[|discriminate Qf].
assert(Seed:Ycu C start_call s(Ybu(YmfO::seed))).
{ refine(Yz8 C start_call s seed(strlit "run_precompile")Qekb.YmfM(YlWR C _ _ _ _ _ As R)_).
intros ps p sh D.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(run_body,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae;exact(Fund en(reached_trans _ _ _ _ _ _ As Ae) (launch_pairs s Cs Pairs en Ae)). }
pose proof(YlWP C start_call s _ YmfP Es(YmfO::seed)l1 Seed Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(Ya9 YpA u)base)by exact(YlWS _ _ _ _ _ Au G).
refine(YlWQ C YpA u _[(strlit "run_frames",YlWX terminal)]YpA d(Yz1 _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Yz8 C YpA u[] (strlit "run_frames") (YlWX terminal) (Ykts _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(YlWY C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(YlWT C s start_call YpA l w Ms Hs _ _).
+assert(Gs:List.Forall(Ya9 start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(Yz1 _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(YlWP C start_call s _ _ Es seed l1(YlWR C _ _ _ _ _ As R)Q3)as Rl.
exact(YlWQ C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x YpA u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(YlWQ C root x _ seed YpA w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->YlWV start0 -> (forall e,reached root x run_body e ->QdXn.frame_values e ->mapped e ->has_heap e ->Yeh C e run_body Qekb.YmfM) ->YbF C root x YR terminal ->panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(YeI p QG.entry_call) \/p q=false) ->List.Forall(Ya9 root x)base ->Ycu C root x(Ybu seed) -> (forall p,reached root x preparation p ->Yb0 preparation p(Yh guestFn_state_restore)QIy.YIM) -> (forall s en,reached root x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYv.pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->YlWO a b base seed=Some n ->YbF C root x Ycl n.
Proof.
intros Top Once Fund Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(Yz1 root x base G)as E.
refine(Qdnc.deep_quote_ok YlWE _ _ _(Ybu seed)400%nat C root x(YSQ root x[] (YiL base)E(List.Forall_nil _))E R _ Ycl n Q).
intros p Mk s Rs Ms Hs;destruct YlWF as(S1&S2&N1&Y1);unfold YlWE in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(Ya9 preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(YlWS _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(YlWQ C preparation s _(YlWI seed)preparation a(Yz1 _ _ _ Gs) (fun f ps p sh n D Q=>YlWR C _ _ _ _ _ Rs R f ps p sh n D(YlWL seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Fund Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End Qekc.
Module Qekd.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QQ QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QG QaT.
Import words alignment.
Import QcQP QT Qcw Qao QQ QJ QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY Qgj QaX QG Qak QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QQ QJ Qab QN QaT QnN Qao QG Qa7 Qau QbaB QY.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QQ QJ Qab QcWq QN QG Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QcN QcO Qdq Qgr QN QT QJ QQ Qaf QY QbJ Qfg QuC Qak SiteTracker FrameIterationWork.
Import QbO.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf QIH QJd QG QaI.
Import Qak Qa5 QfC FrameIterationWork QbX.
Import panProps.
Import words.
Import Qeen Qdne QbX Qak QcL.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Theorem YmfR rate terminal:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->Yeh rate s YR terminal) ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in YlWV start/\ forall row fin sys,reached QG.entry_call start YdM row ->evaluate(YdM,row)=(None,fin) ->reached YdM row Yag sys ->YbF rate Yag sys YR terminal).
Proof.
intro Dear;refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ YlWW Dear))).
intros input ctxt s0 k(Facts&Once&Row);unfold Ye7 in Facts;cbv zeta in Facts|-*;destruct Facts as(M&_).
split;[exact Once|].
intros row fin sys Root Run Site a R Ma Ha.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Top.
destruct(YmaA row fin a(YJ _ _(proj1 M)_ _ Root)Run(reached_trans _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(reached_trans _ _ _ _ _ _ Top R)Y Ma Ha).
Qed.
End Qekd.
Module Qeke.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrR QcJV QdJR.
  Import QdOl.
  Definition put_hashes_price:N:=3000000000000.
Theorem put_hashes_work F:@Yb9 F YF(Yh guestFn_tx_put_blob_hashes)put_hashes_price.
Proof.
refine(Yhx9 Ykq1 30 _[strlit "dst";strlit "buf";strlit "n"]_(Ykq2 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold put_hashes_price in Hx;change(3000000000000)with 3000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_blob_hashes,Ykq1;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye0(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "dst",ValWord d);(strlit "buf",ValWord b);(strlit "n",ValWord n)] /\chain b 32 i/\a<=2000+3000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|unfold after;lia]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(Ykpu b 32 i eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with S:_/\Ykpv _ _|- _=>destruct S as[_ S];unfold Ykpv in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
refine(Ykq3 b 32 i _ eq_refl eq_refl Ch eq_refl _);match goal with S:inside _ _|- _=>refine(Ykq4 _ _ S _)end;vm_compute;discriminate. }
all:stuck Hx.
Qed.
End Qeke.
Module Qekf.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QQ QaP QJ QG QaT QbH Qke QbX QaEw QhS Qbu Qap Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qe7 QfA Qwh Qzn Qxd Q0x Qbb Qao Qa6 QuP Qab QbY QaR QfC Qbu Qap QT QQ.
Import FrameIterationWork QJ Qbq.
Import QdW Qfc Qii Qf5 QnI QkB QcN QcO Qgr Qbe QdKD QdJC QdJc QdJR QdOl QdOp QcL QdnO QdOq.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdnP QG QebM QdPU QdPH QebQ QebO Qbu Qap Qbe QlF.
Definition row_fee:=Eval vm_compute in match Ydr(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yb9 F YF blob_row row_fee.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(YluH,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Import QdnP.
Definition YmfS {F} root(start:state 64 F):=Ya9 root start(strlit "ws_get_account_optional",Qdqx.optional_cost).
Lemma YmfT:covered_starts(fun _ _ s0 k=>YmfS QG.entry_call(set_clock k s0)).
Proof.
refine(Ybn _ _ _ Qdqx.account_prices_ok).
intros input ctxt s0 k Env ps p sh D.
refine(Env(strlit "ws_get_account_optional")ps p sh Qdqx.optional_cost D _).
vm_compute;reflexivity.
Qed.
Definition YmfU:= (strlit "tx_put_blob_hashes",Qeke.put_hashes_price):: (strlit "calculate_blob_gas_price",1700000100)::(strlit "ws_get_account_optional",Qdqx.optional_cost):: (strlit "get_code",Qeiq.code_price)::(strlit "htab_get",Qeiq.get_price):: (strlit "htab_set",QdVM.YL2)::YluE.
Definition YmfV:=List.map strlit["record_pre_state_read";"get_pre_state_account_optional";"get_account_optional";"get_account";"ext_code_of";"modify_state_commit";"increment_nonce";"set_account_balance";"create_ether";"prepare_dispatch"] ++signing_plan.
Definition refresh:=Eval vm_compute in List.fold_left signing_step YmfV YmfU.
Lemma YmfW:List.fold_left signing_step YmfV YmfU=refresh.
Proof. vm_cast_no_check(eq_refl refresh). Qed.
Lemma YmfX {F} root(start:state 64 F):YmfS root start ->List.Forall(Ya9 root start)YluE ->List.Forall(Ya9 root start)refresh.
Proof.
intros Ac Old.
assert(S:List.Forall(Ya9 root start)YmfU).
{ constructor;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _(Qeke.put_hashes_work F)));vm_compute;reflexivity|].
constructor;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _(Qdfv.YlPO F)));vm_compute;reflexivity|].
constructor;[exact Ac|].
constructor;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _(Qeiq.code_budget F)));vm_compute;reflexivity|].
constructor;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _(Qeiq.YmdW F)));vm_compute;reflexivity|].
constructor;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _(QdVM.YVW F)));vm_compute;reflexivity|exact Old]. }
rewrite<-YmfW.
exact(Ypf signing_step(List.Forall(Ya9 root start)) (signing_step_ok root start)YmfV YmfU S).
Qed.
Definition check_quote:=YIt check_marks(YiL refresh)(Yh guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::refresh.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(Ya9 q x)refresh ->List.Forall(Ya9 q x)check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YSQ _ _ _ _(Yz1 _ _ refresh G)_ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(Yktl _ _ _ _ R _ _ _).
destruct YluN as(_&_&_&Only&_).
exact(Yktq start _ _ _(proj1 M)Only(YluP start M _(YdP _ _ _ _ row_work))p H).
Qed.
Print check_price.
End Qekf.
Module Qekg.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qap QN QT QdW Qfc QHK Qyz.
Open Scope N_scope.
Import QdXp QdcH Qdem QdJb.
Local Opaque evaluate Yi.
Definition YmfY:=(1%nat,(strlit "bn254_pairing_check",[top;top])).
Definition YmfZ:=Eval vm_compute in more_rows YZr(zero_row::YlJC)YmfY.
Definition Ymfa:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition Ymfb t:=match record_body YZr t 400 Ymfa[]with Some o=>rc o|None=>0 end.
Definition Ymfc:=Eval vm_compute in Ymfb YmfZ.
Print Ymfc.
Eval vm_compute in Ymfb YlC7.
Eval vm_compute in Ymfb(zero_row::YlC7).
Lemma Ymfd:list_eqb YkVa(more_rows YZr(zero_row::YlJC)YmfY)YmfZ=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ymfe {F}:List.Forall(row_fine F)YmfZ.
Proof.
rewrite<- (YkVc _ row_same _ _ Ymfd).
exact(YkVf YZr _ YmfY YlC6(List.Forall_cons _(zero_row_fine F) (List.Forall_cons _(YlJH F)YlC9))).
Qed.
Theorem Ymff {F}:@Yb9 F YF Ymfa Ymfc.
Proof. refine(YkWk YZr YmfZ Ymfa Ymfc YlC6 Ymfe _). vm_cast_no_check(eq_refl true). Qed.
End Qekg.
Module Qekh.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import List.
Import QQ QJ QcL Qfc Qf5 QPX Qxu Qkr QmN Q7D QLS QoO.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdVM QdXd Qm4.
Definition Ymfg:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition Ymfh:=Yl4t(fun _ _ _=>None).
Definition Ymfi:=YgQ lean_rate Ymfg Ymfh[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition Ymfj p:=awalk lean_rate Ymfg Ymfh[]Ymfi 200[]p.
Definition Ymfk:=Eval vm_compute in match Ymfj journal_body with Some n=>n|None=>0 end.
Print Ymfk.
Lemma Ymfl:awalk lean_rate Ymfg Ymfh[]Ymfi 200[]journal_body=Some Ymfk.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma Ymfm:holds root start Ymfg.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YlN _ _ _ _ _ _(Yl6a F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma Ymfn:YCW root start Ymfh.
Proof. apply YkUe,Yl4u;intros l e q n Q;discriminate. Qed.
Lemma Ymfo:List.Forall(Ybx lean_rate root start)Ymfi.
Proof.
unfold Ymfi;apply YTU;[exact Ymfm|exact Ymfn|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque Ymfi journal_body awalk Ymfk Ymfg Ymfh.
Lemma Ymfp s:reached root start journal_body s ->mapped s ->has_heap s ->YcR lean_rate s journal_body Ymfk.
Proof.
intros R M H;refine(YkZd lean_rate Ymfg Ymfh[]Ymfi root start Ymfm Ymfn(List.Forall_nil _)Ymfo 200%nat journal_body[]Ymfk s Ymfl R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End Qekh.
Module Qeki.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qab QaZh QaN QaX QaP QwT Qau QaCl.
Import QN QT QJ Qe7 QfA Qwh Qzn Qxd Q0x QdJ9 Qgr.
Import QbX QdJ8 QdJA Qjf Qbe FrameIterationWork QG.
Import QU QcE QQ Qm4 QbC0 QaE QazX QazY QbBy ProtectedGlobal QbY.
Import Q2J QdL4 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qxu Qkr QdXd Qekh.
Import Lia.
Local Opaque restore_pass Ymfk.
Theorem Ymfq {F} root(start s:state 64 F):reached root start YGL s ->mapped s ->has_heap s ->Yeh lean_rate s YGL(restore_pass+4+(4+Ymfk)*YES s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=YES st)Ymfk restore_pass _ _ _(YES s)s At M Hp eq_refl).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(Ymfp root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(YiI journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<YES st).
{ destruct(YapM st v Guard Nz)as(snap&len&S&L&Less);unfold YES,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiI journal_body eq_refl(dec_clock st)u _ Run).
+exists(YES u);split;[exact(YapN(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition Ymfr:=restore_pass+4+(4+Ymfk)*YbN.
Definition Ymfs:=Eval vm_compute in 1+(Ymfr+2).
Print Ymfs.
Theorem Ymft {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->YbF lean_rate QG.entry_call start(Yh guestFn_state_restore)Ymfs.
Proof.
intros start Decl M.
change(YbF lean_rate QG.entry_call start(Seq YGL(panLang.Return(Const(n2w 0)))) (1+(Ymfr+2))).
apply paid_seq.
2:{ apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;refine(@YeF F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeZC before initial Decl)as(Count&Cap).
destruct(YeZ7 start(proj1 M)Count)with(p:=YGL)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfGk start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfGc start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(Ymfq _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold Ymfr;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End Qeki.
Module Qekj.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import List.
Import QJ QcL Qfc Qf5 Qxu Qkr QmN Q7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qekh QdOn.
Definition Ymfu:=Eval vm_compute in match Ymfj warm_body with Some n=>n|None=>0 end.
Definition key_fee:=Eval vm_compute in match Ymfj YkqU with Some n=>n|None=>0 end.
Print Ymfu.
Print key_fee.
Local Opaque Ymfi awalk Ymfg Ymfh.
End Qekj.
Module Qekk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qtm Qmi QzZ QMq QSE Que.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QQ QJ QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOm QdOn.
Open Scope N_scope.
  Import Qeaw Qxu QcL.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
End Loops.
End Qekk.
Module Qekl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP QaN QcA QJ Qab Qw9 QiG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qh6 Qtm QDb Qmi QzZ QGd QMq QfD QAM Qpl QOJ QtM QSE Que QkH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QN QaN Qpl QcU QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP QcA Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro Qap QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOn QdOo QdOm QdOr QcL QfM QdPH Qgr QbX QdPU QdSY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW1.
Import QdWl Qwz QdWt QekY.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a) (if has_loop pivot a then plain b else surcharge b)) |Dec _ _ _ b=>plus(Some(YF p))(surcharge b) |DecCall key sh f args b=>match YmfK key sh f args b with|Some d=>plus(Some(YF p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b))) |None=>plus(Some(YF p))(plus(match YkUq prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YF p+flat)else None|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:YmfI root start.
Hypothesis YNA:forall p n,plain p=Some n ->YbF C root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:Ycu C root start rate.
Hypothesis body_ok:YbF C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->YbF C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply YgF in Q as(x&y& [= <-] &Q& ->).
eapply YZT;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply YZT;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(YNA _ _ Qb))|lia].
+eapply YZT;[exact(paid_seq C _ _ _ _ _ _(YNA _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply YZT;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[YmfK ?key ?sh ?f ?args ?tail]=>destruct(YmfK key sh f args tail)as[d|]eqn:Size end.
{ apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply YZT;[refine(YmfL C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(YIA _ _ _ _ _ D Qa). }
apply YgF in Q as(x&y& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUp C _ _ _ _ _ _ _ _ _(YZa C prices rate root start YIA rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qwz.YkUt C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(YIA _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qekl.
Module Qekm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP QaN QcA QY QJ Qab QQ Qak Qw9 QiG Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qh6 Qtm QDb Qmi QzZ QGd Qol QOy QMq QaV QfD QAM Qpl QOJ QtM QSE Que QY QkH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN QQ QaN Qpl QcU Qak QJ Qab QVT QtM QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que Qc0 QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QG QN QJ Qaf QY QaT Qau Qat Qab ProtectedGlobal QT Q7R Q6X QaN Qol Qas Qak QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ QXx Qc0 Qp8 Qw9 QAM Qlf Qb2v QbX QQg Qyl QSD QH3 QtM QjA QSP QcA Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 Qgj QgU Qfq QWH QiY QcGC Qro QaA Qap QaR.
Import QaX QaV Q5u QVQ Qb13 Qh6 QcN QcO QUF QdOi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaV QY QdOn QdOo QdOm QdOr QeaK QcL QfM QdOq QdPH Qki QkB Qgr QdL8 QdPI Qak QbX QGY QdPU QdSY QdW0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW1 QdWj.
Import QdWl Qwz QdWt Qc6 QGR Qka.
Import QdWv QdqI Qdtt QOK QsT QtJ QdVd Qeai Qeio.
Import QdcJ Qej6 Qeka QbX.
  Definition Ymfv:=Eval vm_compute in QehZ.YmcI.
Theorem tx_frame_seed:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall row fin sys,reached QG.entry_call start YdM row ->evaluate(YdM,row)=(None,fin) ->reached YdM row Yag sys ->(YbF band_tx_rate Yag sys(Yh guestFn_run_frames)joint_frames_total/\ Qdne.YlWV start/\YbF band_tx_rate Yag sys FrameIterationWork.YR Ymfv)) /\ YbF band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qej3.capped_flat).
Proof.
intros A C;refine(Ybn _ _ _(Yae _ _(Yae _ _(joint_frames_hold Qddb.first_heads_database A C)(Qekd.YmfR _ _(QehZ.YmcK Qddb.first_heads_database Quh.Ywz(QtJ.Ykhz(QsT.Y2T FrameIterationWork.YR _ _ A)C))))(Qej3.capped_delegation(Yki0(Y2T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k((R&Once&Dear) &D);split.
- intros row fin sys Root Run Site;exact(conj(R row fin sys Root Run Site)(conj Once(Dear row fin sys Root Run Site))).
- intros y At My Hy;refine(YNC Qeir.auth_byte band_tx_rate y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.
Import Qeaw QebG QdTv QdnR QejC QebO Qekf.
  Definition way_price loops c l p:=exit_price(YIt loops c)c(Ybu l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YIt Ybu.
Theorem way_table_ok loops c names:Yik root start c ->YksE root start loops ->forall l m,Ycu C root start(Ybu l) ->way_table loops c l names=Some m ->Ycu C root start(Ybu m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(Yz8 C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlJh _ c(Ybu l)C root start(YSQ root start loops c E L)E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=(strlit "pre_alt_bn128_pairing_check",Qekg.Ymfc)::((strlit "state_restore",QdXd.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y7X)::check_list).
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite Qxu.decl_modexp;reflexivity. Qed.
Lemma Ymfw:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Definition pre_seed:list(mlstring*N):=(strlit "state_restore",Qeki.Ymfs)::((strlit "pre_modexp",Qxu.modexp_paid)::(strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",Qej3.capped_flat)]).
Import QcW Qdnc.
Definition tail_tx:=(strlit "state_restore",QIy.YIM)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (YiL tail_tx) []Yi8 with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (YiL tail_tx) []Yi8=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import Qdnd QdYE Qcf Qfp.
Definition early_rows:=Eval vm_compute in match way_table[] (YiL sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (YiL sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match Qekc.split_quote sign_tx early_rows Ymfv with Some n=>n|None=>0 end.
Lemma launch_checked:Qekc.split_quote sign_tx early_rows Ymfv=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match YlWO prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:YlWO prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.
Lemma tail_position:Qdni.stop_at 6%nat creation_body=Yi8.
Proof. reflexivity. Qed.
Definition creation_quote:=Qdni.prefix_quote 10%nat tail_fee(YIt[] (YiL sign_tx)) (YiL sign_tx) (Ybu depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (YiL sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (YiL sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import Qekk Qdnc.
Definition live_mark(p:prog 64):=if warm_mark p then true else if YkqQ p then true else Ykqi p.
Definition live_fee(p:prog 64):=if warm_mark p then QebG.warm_price else if YkqQ p then QebG.slots_price else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YIt tx_loops(YiL sign_tx)) (YiL sign_tx) (Ybu pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (YiL sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YWM(row_price[] (YiL sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YF Y7Y+(merge_base+0)+exit_fee).
Import QejR.
Definition small_entry:=Eval vm_compute in 1+(YF Ybp+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qekl.
Definition small_quote:=Qekl.surcharge band_tx_rate small_entry pre_plain(YiL sign_tx) (Ybu pre_rows).
Import QejW Qas.
Definition first_op:=Qc0.fresh_tx_call.
Definition later_op:=Ydm false.
Definition first_quote:=row_price[] (YiL sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YWM first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YWM(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 2232000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb band_tx_rate credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qekl.surcharge YiL Yrj message_rows row_table way_table exit_price row_price row_quote YIt YeI tx_loops copy_price warm_price slots_price YktY YktZ del_paid_price deep_quote.
Theorem both_local:YmfS QG.entry_call start ->(forall e,reached QG.entry_call start(Yh guestFn_run_precompile)e ->List.Forall(Ya9(Yh guestFn_run_precompile)e)Qki.Yfe) ->QekY.YmfI QG.entry_call start ->(forall x,reached QG.entry_call start Yag x ->Y7 x) ->List.Forall(Ya9 QG.entry_call start)Yrj ->YbF band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qej3.capped_flat ->row_counts start ->YksE QG.entry_call start tx_loops ->Yb0 QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->Yb0 QG.entry_call start(Yh guestFn_state_restore)QdXd.capped_restore_price ->YbF band_tx_rate QG.entry_call start(Yh guestFn_state_restore)Qeki.Ymfs -> (forall u,reached QG.entry_call start Yi8 u ->Yb0 Yi8 u(Yh guestFn_state_restore)QIy.YIM) -> (forall sys s,reached QG.entry_call start Yag sys ->reached Yag sys merge_program s ->Qb5.Ybr s merge_program Y7X) ->YbF band_tx_rate QG.entry_call start YLq del_paid_price ->forall x,reached QG.entry_call start Yag x ->mapped x ->has_heap x ->cheap_destroys Yag x ->(YbF band_tx_rate Yag x(Yh guestFn_run_frames)joint_frames_total/\ Qdne.YlWV start/\YbF band_tx_rate Yag x FrameIterationWork.YR Ymfv) -> (forall p,reached Yag x QaI.preparation p ->Yb0 QaI.preparation p(Yh guestFn_state_restore)QIy.YIM) -> (forall s en,reached Yag x Yce s ->reached Yce s(Yh guestFn_frame_start)en ->Yl en=Yl s ->QdYv.pairs_ok(Yh guestFn_frame_start)en) ->forall d,YbF band_tx_rate Yag x YcSq(low_builder+low_both*d) ->Yb0 Yag x merge_program(merge_base+merge_byte*d) ->Yeh credit_rate x Yag(small_flat+both_bytes*d).
Proof.
intros Ac PreGiven Hot Arenas G Rows Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Mx Hx Destroy(Frames&Once&Closing)PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(Ya9 Yag x)sign_tx).
{ apply List.Forall_cons;[refine(QdPU.put_given _ _ _ _ _ _(YdP _ _ _ _ Qekg.Ymff));vm_compute;reflexivity|].
apply List.Forall_cons;[refine(QdPU.put_given _ _ _ _ _ _(Yktl _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykth(Yktl _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykti _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply YmfX;[exact(Yktm _ _ _ _ Rx _ Ac)|];apply(YluF _ _ _ M Rx);apply YlVt;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(Yktm _ _ _ _ Rx a). }
pose proof(Yz1 Yag x sign_tx Gl)as E.
assert(Seed:Ycu band_tx_rate Yag x(Ybu pre_seed))by exact(Yktr _ _ _ _ _ _ _ Ymfw(YiE _ _ _ _ _ _ _ Rx Restore) (Yktr _ _ _ _ _ _ _ port_decl(QejD.Yme7 Yag x) (Yktr _ _ _ _ _ _ _ Yl2N Frames(Yktr _ _ _[]_ _ _ Yfth(YiE _ _ _ _ _ _ _ Rx Rows) (Ykts _ _ _))))).
pose proof(way_table_ok band_tx_rate Yag x[] (YiL sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:Ycu band_tx_rate Yag x(Ybu depth_rows)).
{ refine(Yz8 band_tx_rate Yag x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(Qekc.split_row band_tx_rate sign_tx early_rows Ymfv prep_fee launch_fee message_fee Yag start x Rx Once(fun e Re=>Qekb.YmfN e(PreGiven e(reached_trans _ _ _ _ _ _ Rx Re)))Closing(YJ _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc3 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:YbF band_tx_rate Yag x Yi8 tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ya9 Yi8 u)tail_tx).
{ apply List.Forall_cons.
- refine(QdPU.put_given _ _ _ _ _ _(Quick u(reached_trans _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(Yktm _ _ _ _ Hit a). }
pose proof(Yz1 _ _ _ Special)as ET.
exact(YlJh _ _ _ band_tx_rate Yi8 u(YSQ _ _[]_ ET(List.Forall_nil _))ET(Ykts _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Ycu band_tx_rate Yag x(Ybu create_rows)).
{ refine(Yz8 _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(Qdni.prefix_ok 10%nat tail_fee _ _ _ band_tx_rate Yag x(YSQ _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok band_tx_rate Yag x[] (YiL sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->YbF band_tx_rate Yag x p(live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yktf as(_&R2&R3&_);destruct Yktg as(_&_&_&S4&S5&_).
pose proof(Yz1 QG.entry_call start Yrj G)as Orig.
assert(Empty:YksE QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(Qedm.Ylxy band_tx_rate start Loops s Rs). }
destruct(YkqQ p)eqn:Sl.
{ pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(Qedm.Ylxz band_tx_rate start Loops s Rs). }
pose proof(Yc3 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl9P in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->YbF band_tx_rate Yag x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ybu pre_rows)400%nat band_tx_rate Yag x(YSQ Yag x tx_loops(YiL sign_tx)E(Yktp _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:YbF band_tx_rate Yag x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:YbF band_tx_rate Yag x short_exit exit_fee).
{ exact(YksF band_tx_rate Yag x[] (YiL sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Ykts _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:YbF band_tx_rate Yag x merge_exit(small_exit+merge_byte*d)).
{ eapply YZT;[refine(paid_seq _ _ _ Y7Y short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof Ykti as D;rewrite H in D;injection D as ->.
exact(Ys1 band_tx_rate Yag x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,Y7Y;lia. }
eapply YZT;[refine(paid_seq _ _ _ Ybp merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Yktj as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YF Ybp+(low_builder+0)+small_exit)).
unfold Ybp,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,YbF c Yag x first_op first_cost).
{ intro c;exact(YksF c Yag x[] (YiL sign_tx) []first_op first_cost E(List.Forall_nil _) (Ykts _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:QekY.YmfI Yag x).
{ intros pp uu h rr;exact(Hot pp uu h(reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qekl.surcharge_ok band_tx_rate small_entry pre_plain(YiL sign_tx) (Ybu pre_rows)Yag x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:YbF credit_rate Yag x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YNC band_tx_rate credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(YmeP credit_rate Yag x first_op later_op first_cost(later_cost+both_bytes*d)first_cost(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QdVd.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",Qedl.transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (YiL Yrj)both_iteration_rows YdM with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YWM(row_price[] (YiL Yrj)both_iteration_rows YdM)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ya9 QG.entry_call start)Yrj ->YbF both_rate QG.entry_call start Yag small_flat ->YbF both_rate QG.entry_call start YdM both_iteration_flat.
Proof.
intros G P;refine(YksF both_rate QG.entry_call start[] (YiL Yrj)both_iteration_rows YdM both_iteration_flat(Yz1 _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Yktr _ _ _ _ _ _ _ Yktk P(Yktr _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Ykts _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YNC Qedl.decode_rate both_rate _ _ _ _ _ Ms Hs(Qedl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Print both_iteration_flat.
Print both_iteration_flat.
End Qekm.
Module Qekn.
  Import Qbs QaI Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Import Parameters.
Import QG Qak QY Qgj QaX Qaq.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ QgU QaJ QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QmW Qfp Qfx QaG Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qch QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb QdD Qvv.
Import QTO Qgq.
Import ffi.
Import Ql4 Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat QZ Qau Qbs QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ Qag QG QY Qac QaT Qaw Qab QaJ QN1 QZY Qb0z Qmi QxH QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qaq Qcf QaI QG Qak.
Import asm.
Import panLang.
Import Qaf QhK QbJ QaN QaJ QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import QmW Qfp Qfx Qcf.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG.
Import asm.
Import QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QhK QaI.
Import Qaq QbJ.
Import Qcf.
Import Qaa Qbs QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaJ Qab Qau Qr3 QmW Qfp Qfx Qat.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qau.
Import QKQ QN1.
Import Qag Qac Qat.
Import Qaq Qcf QaI Qak QhK QbJ QaN QN QT QJ Qaf QG Qb11 QcCm QaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qcf.
Import extra.
Import option.
Import list.
Import QZ QmW Qfx.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG Qaw Qab QZ QiG Qat QN QT QaX QjA QJ Qaf Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qaq Qy8 QcT8 Qa3 QfS QcH Qb6 Qaw Qfg QAu QcTC QcoH Qcy8 QaX QYQ QI3 Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qaq QY Qy8 QcT8 Qac Qa3 QfS Qaw Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH QbV QAu.
Import Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu QY Qy8 QcT8 Qac Qa3 QfS Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcO Qdq Qfe QcN Qb6 QcH QAu Q5u QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QcxY QcxW Qcxc QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QaJ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx Qaw QbV Qaa QcK QUT Qak Qag Qaq QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaI Qfx Qyl Qac QJ Qab QOH QcF QjA QbV Qfp QY QN QG Qbs.
Import HostMemory.
Import QdD Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QVZ Q2T QxH QclV Q0w Qclq Qaf Qkp.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ QaJ Qfx QaI QaX QczD QbV.
Import byte.
Import QmG QFC QrB QpX Qdu Qaw QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QZ QT QOI Qaa Qao QaG Qac QJ Qab QY QN QG QIx QMD Qag Qch QcK QxH Qaf QIb Qaq QjZ Qkz.
Import SiteTracker Qpv Qjz QbO.
Import QOu QhM Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdD Qaf Qaq QJ QN Qak QCL Qa6p Qa2j QaA3 QdYE Qkp QjS QacZ QdXn Qaa.
Import QhC QtE QnV QY.
Import QaJ Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qcf QaI QG Qak.
Import asm.
Import Qaf QhK QaN QaX QZ Qa3 Qa6 Qbb QbJ Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qaa QdD Qab QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qaq QY Qy8 QcT8 Qac Qa3 QfS QcH Qb6 Qaw Qfg QAu QcTC QcoH Qcy8 QaX QI3.
Import QcTF QcU IRBackCapBuilderShift QJ9 QczD Q3G QmW.
Import QdXn QdYF Qejd QdnT Qejh Qejj QekF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
  Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->QdYv.pairs_ok prologue en.
Proof.
intros C Values.
refine(QdYv.pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yaa _ _ _ _ L)as At;pose proof(YJ _ _ C _ _ At)as Cx.
assert(b=YOv)as ->by(rewrite(Qch.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply QdYv.route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>YgB 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yag sys ->reached Yag sys Yce x ->reached Yce x Yia entry ->Yl entry=Yl x ->QdYv.pairs_ok Yia entry).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YeR(Yae _ _ Ymes QekL.Ymf2))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycn QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yay _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(QdYw.start_pairs entry(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(YkjL 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yay _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMA panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(Yiv _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiPU input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YE x child ->Yj u child 112=panSem.Word m ->~YiO u m ->Yfti u).
{ intros child m Ac Hm Busy;unfold YE in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(Ymen input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjQm _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(YlW0 start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(Ymev input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YSU input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yj p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yj;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YE in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yj u q i=Yj x q i)by(intros;unfold Yj;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(Ymep input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yj v ev' i=Yj x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yj;apply Kept;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yj x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybk in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qekn.
Module Qeko.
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
Import Parameters.
Import QG Qak Qgj QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 Qfp Qfx Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat Qau Qbs QN QT QJ QG QaX QaT Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbJ Qr3 QN QT QJ QG QaT Qab QN1 QZY Qb0z Qmi QxH QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import panLang.
Import QhK QbJ QaN QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfp Qfx Qcf.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QhK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcf QaI QG.
Import asm.
Import QhK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhK QaI.
Import QbJ.
Import Qcf.
Import Qbs QN QT QJ QG QaX QaT Qab Qau Qr3 Qfp Qfx Qat.
Import ffi.
Import QaX QaT.
Import Qab Qau.
Import QKQ QN1.
Import Qat.
Import Qcf QaI Qak QhK QbJ QaN QN QT QJ QG Qb11 QcCm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qcf.
Import extra.
Import option.
Import list.
Import Qfx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QtL Qp8 QG Qab QiG Qat QN QT QaX QjA QJ.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QYQ QI3.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcN.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3 Qdaq QcN Q5u QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QcxY QcxW Qcxc QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QVZ Q2T QxH QclV Q0w Qclq Qfg.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QaX QYQ QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak QEl QJ QF2 Qwg QQt Qcf QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl QJ Qab QOH QcF QjA Qfp QN QG Qbs.
Import HostMemory.
Import Qao.
Import alignment.
Import QcvS Q19 QQt Qwg QVZ Q2T QxH QclV Q0w Qclq.
Import Qgw QcTr QJq Qa3.
Import Qau Qcwd QSh QYQ Qfx QaI QaX.
Import byte.
Import QmG QFC QrB QpX Qdu QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QOI Qao QJ Qab QN QG QIx QMD QcK QxH QjZ Qkz.
Import SiteTracker Qpv QbO.
Import QOu Qjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QCL Qa2j QdYE QjS QacZ.
Import QhC QtE QnV.
Import finite_map alist.
Import QN QT QJ Qcf QaI QG Qak.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qa5.
Import QJ QaI Qer Qa3.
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
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab QaI Qcf QG.
Import SourceSemantics.
Import Qak QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK Qdu Qy8 QcT8 Qa3 Qfg QcTC QcoH Qcy8 QaX QI3.
Import QcTF QcU IRBackCapBuilderShift QJ9.
Import QdYF Qejd Qejh Qejj QekF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Import Qekn.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yag sys ->reached Yag sys Yce s ->reached Yce s Yia en ->Yl en=Yl s ->QdYv.pairs_ok Yia en).
Proof.
refine(YWA 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(YxH 3 _ _ _ _ H1)(YxH 3 _ _ _ _ H2)(YxH 3 _ _ _ _ H3)Same(raised 3 e)(YxH 3 _ _ _ _ Re)).
Qed.
End Qeko.
Module Qekp.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QcQZ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 Qav QaX QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QJ Qab QN QaT Qao Qa7 Qau QbaB.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA.
Import Qki QsT QdKs QcO Qdq Qgr QuL QEb QN QT QJ Qcow Qaf QbJ Qfg QuC Qk5 Q8Z Qav SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Local Definition Ymfx:list funname:=Eval vm_compute in grow_preparation 30(source_callees(Yh guestFn_run_precompile)).
Local Definition Ymfy(f:funname):bool:=existsb(fun g=>bool_decide(f=g))Ymfx.
Example precompile_routes:forallb(YaG union_header Ymfy)(functions guestAst)=true/\excludes_site union_header Ymfy(Yh guestFn_run_precompile)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ymfz:YmA(Yh guestFn_run_precompile)(Yh guestFn_htab_union_into)Ykes.
Proof.
refine(Ybn _ _ _ YcE).
intros input ctxt s0 k Facts s At en r t j Inside;exfalso.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct precompile_routes as(R1&R2).
pose proof(YaS _ _ R1 _ _ _ _(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)R2 Inside)as No;discriminate No.
Qed.
End Qekp.
Module Qekq.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT Qke QbX QaEw QhS Qap Qab Qai Qko.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT Qc6 QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qebg QdJT Qebc QecH QecI Qdcw Qdcq.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlLX start s ->I s 400000000) /\ (forall s t fuel,YlLX start s ->I s fuel ->reached QG.entry_call start YdM(dec_clock s) ->evaluate(YdM,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8279+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM flat -> (forall s u,reached QG.entry_call start YdM s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->Yeh C s YdM(fixed+rate*u)) ->live_debits start debit ->YbF C QG.entry_call start Yen(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvY C QG.entry_call start tx_guard YdM(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEU YdM eq_refl _ _ Step).
- pose proof(YlLg _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YF(While tx_guard YdM))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YF(While tx_guard YdM))with 4 in X.
destruct(YluY input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(YkVI s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qekq.
Module Qekr.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT Qaw Qke QbX Qb6 QcH QaEw QhS Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO QX9 QdJ8 QdJ9 Qdq Qgr QaR QbY QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QecI Qekq QcN QcO Qdq Qaw QcH Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdM s ->evaluate(YdM,s)=(None,t) ->mapped s ->has_heap s ->Yeh C s YdM b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)YdM flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)Yen(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdM,s)=(None,t))D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qekr.
Module Qeks.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaO QaP Qad Qae QJ QG QaT Qke QbX Qak Qac Qas QaEw QhS Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJT Qebb QDM Qebc QcL Qc6 Qdtt.
Lemma discounted C D a b ov p q r i j k:D<=C ->q+400<=p ->i+D*q<=a+D*p ->j+C*r<=b+C*q ->k=ov+i+j ->k+C*r<=ov+a+b-(C-D)*400+C*p.
Proof. intros CD Grow I J Eq;pose proof(N.mul_le_mono_l _ _(C-D)Grow);nia. Qed.
  Definition row_fee C b:=Yahh+Qedl.transaction_paid+b-(C-Qedl.decode_rate)*400.
Lemma row_paid {F} (start st u:state 64 F)C b:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdM st ->evaluate(YdM,st)=(None,u) ->has_heap st ->Qedl.decode_rate<=C ->YbF C YdM st Yag b ->Yeh C st YdM(row_fee C b).
Proof.
intros M B U P At Run Hs CD Pay r t k E Nt W.
rewrite Run in E;injection E as<- <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVF start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(Yahi st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&Dw&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&Jw&To&Sum).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycpo decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) & (_&Top&_) &Grow1&_).
assert(Hd:has_heap decode)by(unfold has_heap;rewrite G1;exact Hs).
destruct(Qedl.transaction_ok _ _ decode(reached_root _ _)Md Hd _ _ _ Dec ltac:(discriminate)Dw)as(X&Y).
assert(He:has_heap entry)by(unfold has_heap;rewrite G2;exact(Y eq_refl)).
destruct(Pay entry To(path_mapped _ _ _ _ Ms To)He _ _ _ Tx ltac:(discriminate)Jw)as(A&Z).
split;[|intros _;unfold has_heap;rewrite G3;exact(Z eq_refl)].
cbn[owed resumes]in X,A|-*.
unfold room in X,A|-*;rewrite G1 in X;rewrite G2 in A;rewrite G3.
apply(discounted C Qedl.decode_rate Qedl.transaction_paid b Yahh(room st)(room dend)(room z)d j k CD);[|exact X|exact A|exact Sum].
change(w2n h1<=w2n Yy)in Top.
rewrite(Yv7 st h Ph ltac:(lia)),(Yv7 dend h1 H1 Top);lia.
Qed.
End Qeks.
Module Qekt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qau Qa7 QaP Qgl QaN QY QJ Qab Qak Qw9 QiG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qtm Qmi QzZ Qaw QMq QSE Que QY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QN QaN QcU Qak QJ Qab Qaw Qtm Q7A QHI QBQ Que Qfg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qbs QaP Qdr QN QJ QaT Qau Qat Qab ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 QcO Qdq Qfe QcH Qb6 QdPT QY QdOn QdOo QdOm QdOr QeaK QcL QdPH Qki QkB Qgr QdPO Qak QbX QGY QdPU QdSY QdW0 QdW1 QdWj QdWl Qwz QdWt QdWv QdqI Qu7 QdX9 QdW7 QOK QsT Qej6 Qeaw QebG QebI QebJ QejC QebR Qekk Qdnc QdpA QejR QdVd Qekm Qekr Qebd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QcH Qb6 QdJS QcO.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Definition row_fee:=Eval vm_compute in Qeks.row_fee both_rate small_flat.
Print row_fee.
Theorem warm_tx_paid:Yjq YCP YCf ->YHH ->normal_rows both_rate row_fee.
Proof.
intros G Bl;assert(D:YktV)by(refine(Ybn _ _ _(YktS YcE YeR));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _(Yae _ _(Yae _ _ Qekf.YmfT Ygi)YcE)Yltu) (Yltt YcE YeR))(Yae _ _(YksY G Bl)(Yae _ _(Yae _ _ covered_row_counts Qeb7.YltO)(Yae _ _(Yae _ _ covered_receipt(Yae _ _ QdXd.state_restore_covered(Yae _ _ Qdnk.YlWr(Yae _ _ QekK.Ymf1(Yae _ _ Qeko.transaction_pairs(QsT.YkhY(Yh guestFn_run_precompile) (QsT.Y2T _ _ _ G)Qekp.Ymfz Bl))))))(Yae _ _(transaction_merge_work YcE YeR)(Yae _ _(low_heap_at YcE YeR band_tx_rate ltac:(vm_compute;discriminate))(Yae _ _(Yae _ _(transaction_merge_delta YcE YeR)D)(Yae _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(((((Ac&Setup) &Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs&PreGiven) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yab _ _ _ Setup)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros row fin Site Run Map Heap.
assert(InnerL:List.Forall(Ya9 YdM row)Yrj).
{ refine(List.Forall_impl _ _ L);intros a;exact(Yktm _ _ _ _ Site a). }
assert(Pay:YbF both_rate YdM row Yag small_flat).
{ intros x Seen Mx Hx;pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Rx;refine(Yla5 credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M Ac PreGiven(QekY.YmfJ _ M B U P) (fun x R=>YkV5 _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo(Qeki.Ymft _ _ k Setup M)Quick Merge Sweep x Rx Mx Hx(Destroy x Rx) (Frames row fin x Site Run Seen) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YdX 1 z)(Yju 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YdX 1 z)(Yju 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j). }
exact(Qeks.row_paid _ row fin both_rate small_flat M B U P Site Run Heap ltac:(vm_compute;discriminate)Pay).
Qed.
End Qekt.
Module Qeku.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.
Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdSj Qb2 QbX Qbg QaV Qav Qdl Qc4 QY QG QN QT QJ Qaf QQ QaS Qai QPM Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qebf QdT QcI0 Qebg.
Theorem Ymg0 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> ~QecM.Ylvf start ->reached QG.entry_call start Yen s ->YaK 2749148992(globals s).
Proof.
intros D start M U P Large At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfz _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc3 YJz _ _ _ _ C R Mark)as Z;rewrite Yl31 in Z;destruct Z as[<-|[]].
pose proof(YJ _ _ C _ _ R)as Cb.
refine(YpF YluW YaO b s Yen 2749148992 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaS _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjN,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y1J b _ Yk3 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
assert(Root:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction) (set_locals ls(dec_clock b))).
2:{ destruct(QecM.journal_floor input ctxt s0 k _ 0 D Root(N.le_0_l _)U P b R)as[_[Small|Big]];[contradiction|exact Big]. }
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qeku.
Module Qekv.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT Qke QbX QaEw QhS Qap Qab Qai Qko.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT Qc6 QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import QdJT Qebc QecH QecI Qdcw Qdcq Qeku.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlLX start s ->I s 400000000) /\ (forall s t fuel,YlLX start s ->I s fuel ->reached QG.entry_call start YdM(dec_clock s) ->evaluate(YdM,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*7178+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM flat -> (forall s u,reached QG.entry_call start YdM s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->Yeh C s YdM(fixed+rate*u)) ->live_debits start debit -> ~QecM.Ylvf start ->YbF C QG.entry_call start Yen(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)Large s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YlvY C QG.entry_call start tx_guard YdM(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YEU YdM eq_refl _ _ Step).
- pose proof(YlLg _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YF(While tx_guard YdM))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YF(While tx_guard YdM))with 4 in X.
destruct(Ymg0 input ctxt s0 k s D Ms U P Large At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=7178).
{ unfold heap_rank,row_bytes;rewrite(YkVI s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2749148992)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qekv.
Module Qekw.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP QJ QG QaT Qaw Qke QbX Qb6 QcH QaEw QhS Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qe7 QiW QfA QcN QcO QX9 QdJ8 QdJ9 Qdq Qgr QaR QbY QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QecI Qekv QcN QcO Qdq Qaw QcH Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdM s ->evaluate(YdM,s)=(None,t) ->mapped s ->has_heap s ->Yeh C s YdM b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0)YdM flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=> ~QecM.Ylvf(set_clock k s0) ->YbF C QG.entry_call(set_clock k s0)Yen(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small)Large.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb(set_clock k s0)M Base(Ygc _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdM,s)=(None,t))D M Base U P Flat _ _ Large).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qekw.
Module Qekx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QdP QdKR QJ QaN.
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
Import QT QN QbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ QcL Qfc Qdti.
  Definition rounding(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Yli0/\w2n n<=2^w2n d/\2^w2n d<=1+2*w2n n|_,_=>False end.
Theorem Ymg1 F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 rounding).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylhy eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Yli0 in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Ye0(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\2^w2n d<=1+2*w2n n/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(2^0)with 1;unfold after;lia].
- intros l w1 a(d& -> &Ld&Size&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Yli1(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply Yt2 in G1;cbn[word_cmp]in G1;rewrite Yqv in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YXE by(unfold wrap;lia);rewrite N.pow_add_r;change(2^1)with 2;unfold after;lia].
+apply YAo in G1;cbn[word_cmp]in G1;rewrite Yqv in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold rounding,Yli0;repeat split;assumption].
Qed.
Theorem Ymg2 F:@spec_ok F(strlit "ceil_log2") (held modest 1000 rounding).
Proof. exact(Ylhu F _ _ _ _ _ _ _ Ylhy ltac:(vm_compute;reflexivity) (Ymg1 F)). Qed.
End Qekx.
Module Qeky.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QdP QdKR QJ QaN.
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
Import QT QN QbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ Qc6 QcL QdJo Qfc Qdti.
Import Qekx Qdtj.
  Definition Ymg3 m:N:=59500000000+28000*m.
Definition Ymg4 m(vs:list(panSem.v 64)):=YliD vs/\ match vs with[_;panSem.Val(Word n);_;_]=>w2n n<=m|_=>False end.
Definition Ymg5:specs:=[(strlit "ceil_log2",held modest 1000 rounding);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True)); (strlit "alloc",Ylhv);(strlit "memcpy",guarded QBL.fits copy_price YkQ9);(strlit "memzero",guarded QBL.fits YkQD(fun _ _=>True));(strlit "sha256_pair",Yfq Yli8);(strlit "heap_release",Yfq 5)].
Lemma Ymg6 F:@specs_ok F Ymg5.
Proof.
unfold Ymg5;repeat(apply specs_cons;[|]);[exact(Ymg2 F)|exact(Yli6 F)|exact(Yli7 F)|exact(Ylhw F)|exact(YkQC F)|exact(YkQE F)|exact(pair_flat F)|exact(YliA F)|exact specs_nil].
Qed.
Lemma Ymg7(n d s:word 64)a b:rounding[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n s<=1+2*w2n n/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln&Bound)Sh Sp;unfold Yli0 in Ld;pose proof(Yli1(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite YliF in Sp by exact Up;pose proof(Ylhx b);pose proof(Ylhx a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln,Bound;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split;[exact Bound|split]]]].
- apply YliF;change(2^28)with 268435456;lia.
- rewrite YliF;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac fit_sizes:=match goal with L:rounding[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(Ymg7 n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Bound& ?Vn& ?Vr)end.
Theorem Ymg8 F m:@spec_ok F(strlit "merkleize") (heaped(Ymg4 m) (Ymg3 m) (fun _ _=>True)).
Proof.
apply(body_ok F Ymg5 40 _ _ _ _ _(Ymg6 F)YliC eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as((Gn&Gl) &Len).
unfold guestFn_merkleize;open_step;unfold Ymg5;twalk;try solve[apply Hx;unfold after,Ymg3 in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,Ymg3 in*;lia].
all:try solve[apply Hr;[unfold after,Ymg3 in*;lia|exact Logic.I]].
all:fit_sizes.
all:try solve[unfold QBL.fits,YkQ8;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,Ymg3 in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye0(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,Ymg3;lia|split;intro Gc].
- apply Yt2 in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,Ymg3 in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(YliG _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Ye0(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Ymg3;lia|split;intro Gj].
+apply Yt2 in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Yli8 in*;try solve[apply Hx;unfold after,Ymg3 in*;lia].
eexists;split;[reflexivity|rewrite YXE by(unfold wrap;lia);unfold after;lia].
+apply YAo in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,Ymg3 in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=59426014000+28000*m)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,Ymg3 in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye0(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=59426014100+28000*m+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Ymg3;lia|split;intro Gj].
+apply Yt2 in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Yli8 in*;try solve[apply Hx;unfold after,Ymg3 in*;lia].
eexists;split;[reflexivity|rewrite YXE by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,Ymg3 in*;lia].
all:apply Hr;[unfold after,Ymg3 in*;lia|exact Logic.I].
Qed.
Theorem Ymg9 F m:@spec_ok F(strlit "merkleize") (held(Ymg4 m) (Ymg3 m) (fun _ _=>True)).
Proof. exact(Ylhu F _ _ _ _ _ _ _ YliC ltac:(vm_compute;reflexivity) (Ymg8 F m)). Qed.
Definition row_n(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_;_]=>w2n n|_=>0 end.
Definition row_spec:spec:=fun vs=>held YliD(Ymg3(row_n vs)) (fun _ _=>True)vs.
Lemma YmgA F:@spec_ok F(strlit "merkleize")row_spec.
Proof.
intros ps b sh D s w vs kx kr M W L Sh(G&H&X&R).
apply(Ymg9 F(row_n vs)ps b sh D s w vs kx kr M W L Sh).
split;[split;[exact G|]|exact(conj H(conj X R))].
destruct vs as[|p[|[[n]|?|? ?] [|[[l]|?|? ?] [|o[|? ?]]]]];try contradiction;apply N.le_refl.
Qed.
End Qeky.
Module Qekz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QdP QaZ QdKR QJ QaN.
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
Import QT QN QbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ Qc6 QcL QdJo Qfc Qdti Qdtj.
  Import Qdtk Qeky.
  Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylhv);(strlit "merkleize",Qeky.row_spec); (strlit "memcpy",guarded QBL.fits copy_price YkQ9);(strlit "memzero",guarded QBL.fits YkQD(fun _ _=>True));(strlit "sha256_pair",Yfq Yli8);(strlit "heap_release",Yfq 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(Yli7 F)|exact(Ylhw F)|exact(YmgA F)|exact(YkQC F)|exact(YkQE F)|exact(pair_flat F)|exact(YliA F)|exact specs_nil].
Qed.
Definition progress_fee:N:=3490000000000.
  Definition rounds_at(n:word 64) (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkYr w/\a<=h+60000000000*k+28000*w2n off/\a<=h+60000000000*k+28000*w2n n.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive") (heaped YliN progress_fee(fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)YliO eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold YliN,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye0(rounds_at n base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ao&Ak);reduce;split;[apply Hx;unfold after,progress_fee in*;lia|split;intro Gc].
- apply Yt2 in Gc;cbn[word_cmp]in Gc;rewrite Yqv in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
unfold Qeky.row_spec;twalk;try assumption;unfold YliD,Ymg3 in*;cbn[row_n]in*;try match goal with|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) <>n2w 0|- _=>apply Yt2 in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_lt in H|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) =n2w 0|- _=>apply YAo in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_ge in H|H:word_cmp Lower _ _=true|- _=>cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_lt in H|H:word_cmp Lower _ _=false|- _=>cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_ge in H end;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(YliP _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YXE by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after;lia|shown;fail].
- clear Gc;assert(Ak':a<=3484000006000)by lia;clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Ye0(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=3484000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply Yt2 in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Yli8 in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
End Qekz.
Module QelA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QdP QdKR QJ QaN.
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
Import QT QN QbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ Qc6 QcL Qfc Qdti Qdtj.
  Import Qdtk.
  Lemma YmgB(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->w2n(r*n2w 32-n)%w<=31.
Proof.
intro Sh;unfold wordLang.word_sh in Sh;destruct(andb(negb _)_);[discriminate Sh|];injection Sh as<-.
set(c:=(n+n2w 31)%w). set(q:=word_lsr c 5).
assert(Q:w2n q=w2n c/32)by(unfold q;rewrite w2n_lsr;reflexivity).
set(d:=w2n c mod 32).
assert(L:d<32)by(apply N.mod_lt;discriminate).
assert(E:w2n c=32*w2n q+d)by(rewrite Q;apply N.div_mod;discriminate).
pose proof(w2n_lt c)as B;change(dimword 64)with 18446744073709551616 in B.
assert(A:(q*n2w 32+n2w d)%w=c).
{ rewrite<-(n2w_w2n c)at 1.
unfold word_mul;change(w2n(n2w 32:word 64))with 32;rewrite word_add_n2w.
f_equal;lia. }
replace c with(n+n2w(31-d)+n2w d)%w in A at 1 by(unfold c;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(31-d+d)with 31 by lia;reflexivity).
apply(f_equal(fun x=>(x-n2w d)%w))in A;cbv beta in A;rewrite !WORD_ADD_SUB in A.
rewrite A,WORD_ADD_SUB2,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YmgC F:@spec_ok F(strlit "st_le64") (Yfq 74).
Proof. flat. Qed.
Definition YmgD:specs:=[(strlit "memzero",guarded QBL.fits YkQD(fun _ _=>True));(strlit "st_le64",Yfq 74);(strlit "sha256_pair",Yfq Yli8)].
Lemma YmgE F:@specs_ok F YmgD.
Proof. unfold YmgD;repeat(apply specs_cons;[|]);[exact(YkQE F)|exact(YmgC F)|exact(pair_flat F)|exact specs_nil]. Qed.
Lemma YmgF:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YmgG F:@spec_ok F(strlit "mix_in_length") (Yfq 15000).
Proof.
apply(body_ok F YmgD 20 _ _ _ _ _(YmgE F)YmgF eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_mix_in_length;open_step;unfold YmgD;twalk;brief;unfold Yli8 in*;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|exact Logic.I].
Qed.
Definition pack_table:specs:=[(strlit "alloc",Ylhv);(strlit "memcpy",Yfq 3825909825638);(strlit "memzero",guarded QBL.fits YkQD(fun _ _=>True))].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylhw F)|exact(copy_flat F)|exact(YkQE F)|exact specs_nil]. Qed.
Definition pack_fee:N:=3825909827000.
Lemma YmgH a(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->YkQD[a;panSem.Val(Word(r*n2w 32-n)%w)]<=686.
Proof. intro Sh;exact(YliH 36 65 _ 31(YmgB _ _ Sh)). Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)pack_fee YliS).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)YliT eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r|- _=>pose proof(YmgB n r R)as Width end;try solve[unfold QBL.fits,YkQ8;cbn[List.rev List.app];unfold wrap;lia];try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r,H:?k<=YkQD[?a;_] |- _=>pose proof(N.le_trans _ _ _ H(YmgH a n r R));clear H end;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold YliS,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)pack_fee YliS).
Proof. exact(Ylhu F _ _ _ _ _ _ _ YliT ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
  End QelA.
Module QelB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QQ QdP QdKR QJ QaN.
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
Import QT Qb5 QQ QN QbY QaA.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qg1 QaA QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdtb Qb5 QaR Qe3 QaA QbY QT QN QQ QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ QcL QdJo Qfc Qdti Qdtj.
  Import Qdtk Qdtl Qekz QelA.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped YliN progress_fee(fun _ _=>True));(strlit "mix_in_length",Yfq 15000)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(YmgG F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=3490000016000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks") (heaped YliN list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold YliN in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)pack_fee YliS); (strlit "htr_plist_chunks",heaped YliN list_fee(fun _ _=>True));(strlit "heap_release",Yfq 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(Yli7 F)|exact(pack_held F)|exact(list_heaped F)|exact(YliA F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=7315909844000.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)bytes_fee(fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia].
all:first[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]|idtac].
all:match goal with H:YliS _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
Definition round_fee:N:=7315909844100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)bytes_fee(fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F(s:state 64 F):mapped s ->has_heap s ->Qb5.Ybr s(loop_part YliV)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(round_table_ok F)M(Yhri s)_).
intros w W;pose proof(proj1(YkYt s w W)H)as Hw.
let v:=eval vm_compute in(loop_part YliV)in change(loop_part YliV)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in*;unfold after in*;try lia.
Qed.
End QelB.
Module QelC.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96.
Local Opaque Yi evaluate Yh.
Import QcL.
Import panProps.
Import QdP.
Open Scope N_scope.
Import Qdtm Qdtl QaIo QU QaR Qfy QgJ Qaa.
Local Opaque evaluate Yi.
  Lemma YmgI {F} (s t:state 64 F)txs n i r:mapped s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w i)->w2n txs+16*n+32*n<=2952790016 ->i<n ->evaluate(Yc7s Transactions,s)=(r,t)->(r=None \/r=Some panSem.Continue)->n-i<=5242880.
Proof.
intros M T I Room Less Run A.
assert(D:memaddrs s(Ypl txs i)).
{ destruct(eval s(panLang.Load One Yc7q))eqn:R.
- cbn[eval]in R;rewrite(Yc7x s txs i T I)in R.
cbn[ValWord mem_load mem_load_f]in R.
destruct(is_wf_shape _ _)in R;try discriminate;destruct(classical_dec _)in R;[assumption|discriminate].
- unfold Yc7s in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body Yc7r QaY.discard extra.OPT_MMAP]in Run.
destruct(eval s(panLang.Load One Yc7p));rewrite ?R in Run;cbn[option.OPTION_BIND]in Run;destruct A as[->| ->];discriminate. }
rewrite(proj2 M)in D;pose proof(proj1(YCt _ D))as Lo.
unfold Ypl in Lo;rewrite Yo in Lo by(change(dimword 64)with 18446744073709551616;lia).
unfold sourceBase in Lo;lia.
Qed.
End QelC.
Module QelD.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa96 QG.
Local Opaque Yi evaluate Yh.
Import Qc6 QcL.
Import panProps.
Import Qac QdP.
Open Scope N_scope.
Import QecX Qdtm Qdtl QaIo QaIr QU QdB Qbu Qap QaR QecY QelB QelC.
Definition fits {F}(start:state 64 F):=exists head n txs,reached QG.entry_call start Yc87 head/\count n head/\ n<=7864320/\ Ya head(strlit "txs")txs/\w2n txs+16*n+32*n<=2952790016.
Lemma YmgJ {F} (head s:state 64 F)txs:mapped head ->Ya head(strlit "txs")txs ->reached YPT head YPT s ->Ya s(strlit "txs")txs.
Proof.
intros M Seed R.
set(g:=Yc7o "ntx"). set(b:=Yc7s Transactions).
change(reached(While g b)head YPT s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\Ya v(strlit "txs")txs) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &T)|Ex];[|right;exact(YBS _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
pose proof(YhZ(strlit "txs")b 0 eq_refl(dec_clock x)txs T)as C.
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>rewrite E in C;destruct K as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in C;exact C end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition fee:=YF YPT+(YF YPT+round_fee)*5242880.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->fits start ->Yb0 QG.entry_call start YPT fee.
Proof.
intros M Base(head&n&txs&Site&Init&Bound&Txs&Room)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(YcjK head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylvq _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc7o "ntx"). set(b:=Yc7s Transactions).
unfold fee;eapply N.le_trans.
- refine(YnU YF g b(fun x l=>reached QG.entry_call start YPT x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=N.min 5242880(n-i) /\Ya x(strlit "i")(n2w i))round_fee _(N.min 5242880(n-j))s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (Ylit start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<N.min 5242880(n-i) /\reached QG.entry_call start YPT y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=N.min 5242880(n-j) /\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
pose proof(YmgJ head x txs(path_mapped _ _ _ _ M Site)Txs(Ylvq _ _ _(proj1 M)Site Here))as T.
pose proof(YmgI(dec_clock x)y txs n i z(path_mapped _ _ _ _ M Here)T Ix Room D Step Active)as Space.
exists(N.min 5242880(n-(i+1)));split;[lia|split].
- change YPT with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7u x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QelD.
Module QelE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QedD QedE.
Lemma array_prefix {F} (origin start s:state 64 F)hp n txs:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc8A s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->Ya s(strlit "txs")txs ->w2n txs+16*n<=w2n hp ->towards Yc8A s->QelD.fits origin.
Proof. intros Whole M Site H Lo Hi Nw Cap Tx Fit E.
destruct(YLK payload_hash_body start s(strlit "m2")Yc89 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YlwQ payload_hash_body start b(strlit "roots")(Yc85 "ntx")Yc88(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc8B b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n,txs;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;split;[lia|split;[apply Kept;congruence||discriminate|lia]]]].
Qed.
Lemma tx_path_bound {F} root(start s:state 64 F)pl txs n:reached root start Y8d s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Y8d s ->exists b,reached root start Yc8A b/\towards Yc8A b/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc8C s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc8C c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaT]|];split;[apply YaT|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End QelE.
Module QelF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QoF Qfm QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt.
Import QaIv QaIw QaIx QaIy Qecp QaIz QaIu QedD QelE QedH.
Lemma stage_path {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaK(w2n ch)(globals start) ->reached payload_hash_body start Y8d s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n txs+16*n<=w2n ch ->towards Y8d s ->QelD.fits origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap Fit E.
assert(Heap:YaK(w2n ch)(globals s)).
{ refine(YnV payload_hash_body start _(proj1 M)_ Yc8K tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(array_prefix origin start b hp n txs Whole M Inside Hb ltac:(lia)Hi Bn Cap Btx ltac:(lia)Run).
Qed.
Theorem payload_path_funds {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc8f(memory s)pl hp scratch ->towards payload_hash_body s ->QelD.fits origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YlwU s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc8g s b hp scratch pl)as Cell1.
exact(stage_path origin s b hp pl txs ntx Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap TFit Body).
Qed.
End QelF.
Module QelG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI1 QaI2 QaI8 QaHp QaHk QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB QaID QaIE QaIF QaIG QaIH QaII QaHq QaIK QaIL QaIN QaIM QaIO QaIR Q3n QaGW QaGX QaGY.
Import QaIT QaIU QaGZ QaIS QaIV QaIW QaIX QaIY QaIZ QaGo QaIa QaGk QaIb QaIc QaIM QaIe QaIf QaIg QaIh QaIi QaIj QaIN QaIk QaID QaIl QaIm QaIn QaIJ QaII QaIo QaIH QgJ QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaIx QaIy QaIz QaJ0 QaLP Qecq QaUo QedD QedE QelF.
Lemma path_field {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc7W s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc8f(memory s)pl hp scratch ->towards Yc7W s ->QelD.fits origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7Q 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7X s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(payload_path_funds origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem path_request {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin Y1i s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ3(memory s)si ch scratch ->towards Y1i s ->QelD.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7W Yc7V).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YLK Y1i s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(YlwQ Y1i s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(YlwO Yc7W Yc7V c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaj _ _ Keys Y1i s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7W c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(path_field origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJ1 _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem main_path_funds {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ3(memory s)si hp scratch ->towards payload_hash_call s ->QelD.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YcgQ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(path_request origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QelG.
Module QelH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY QU.
Import asm.
Import Qw4.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qaw Qbo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaY QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qaw Qbo QaHf QaHi Qecm QaHg QaHh.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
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
Import QN QT QU QaN QJ QQ Qad Q4L Q3t Q6z QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe QaGz QaGy QaH0 QaN Qgv QaGf QaGg Qac QMc Qad Qae QaGh QaGc QaGa QaGS Q3n Q3S QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaH4 QaH3 QMc Qw4 QaH7 QaH6 Qkj QaHf QaHC QaH9 Qah Qaw Qbo QaHk QaHj Qag QaUn QaUo Qecn QaLP QaIz QaIM Qeco.
Local Opaque guestAst evaluate_decls.
Import QaHi QaHh QaHg QaUs QaUq Qecr Qecs Qaw QY.
Import QedD QedE QelG QedK Qdtm QaIo.
Theorem decoder_path_funds input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YPT u ->QelD.fits(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(QedK.main_crosses_decoder HostMemory _ start _ u YPT M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YcgO input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(YlwQ Yom c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached Yom c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(YlwO payload_hash_call Ya1l h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yac fin(n2w 32))).
{ pose proof(Ycgb start d M(Yab _ _ _ D)At)as Ad.
pose proof(Qaw.YbKq d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(Ycge _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(main_path_funds start h si fin(Yac fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash).
Qed.
End QelH.
Module QelI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN Qbu.
Open Scope N_scope.
Import QJ.
Import Ast.
Local Opaque Yi evaluate source_work.
Import Qfc Qii Qecd.
Open Scope hol_string_scope.
Definition boxes:=take[] (fast_leaves,[]) (Row 21 "htr_pcontainer" [top;(0,19);top]).
Lemma YmgK F:good F boxes.
Proof. apply take_good;[constructor|split;[apply fast_sound|constructor]]. Qed.
Eval vm_compute in snd boxes.
Definition YmgL(p:prog 64):option N:=match p with|panLang.Call _ f _=>if bool_decide(f=strlit "htr_pcontainer")then option_map rc(plan_price[]boxes 1 p[])else None|_=>None end.
Lemma YmgM {F} p n:YmgL p=Some n->@Yb9 F YF p n.
Proof.
destruct p;try discriminate;unfold YmgL.
destruct(bool_decide _);[|discriminate].
destruct(plan_price _ _ _ _ _)as[quote_result|]eqn:B;[|discriminate].
intros[= <-]s r t k M E Nt W.
destruct(YmgK F)as[Env All].
exact(proj1(price_sound _ _ 1 F(known_ok F(fst boxes) (snd boxes)Env All) (any_loop_ok F[] (List.Forall_nil _) (fst boxes)Env)_ s[]quote_result M(knows_none F s)B r t k E Nt W)).
Qed.
End QelI.
Module QelJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN Qbu.
Open Scope N_scope.
Import QJ.
Import Ast.
Import QbQ Qecd QBt.
Local Opaque Yi evaluate source_work.
Import Qecg.
Import lemmas.
Import Qech QelI.
Definition sites p:=match YmgL p with Some n=>Some n|None=>Ylw0 list_fee p end.
Lemma YmgN {F} p n:sites p=Some n->@Yb9 F YF p n.
Proof.
unfold sites;destruct(YmgL p)eqn:B.
- intros[= <-];exact(YmgM _ _ B).
- exact(Ylw1 list_fee(@list_work)p n).
Qed.
Definition total_requests:=Eval vm_compute in match call_site_quote sites(YaN fast_leaves)QdPb.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb9 F YF QdPb.requests total_requests.
Proof. refine(Yaam sites YmgN _ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QelJ.
Module QelK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qe3 QT QN QQ QdP QdKR QJ QaN QdPa.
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
Import QT Qbe QQ QN QbQ QbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QQ QJ Qah QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QdPb.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaR Qe3 QbY QT QN QQ QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Import QdJR QJ Qc6 QcL Qdtc Qdtl Qdtm Qecd Qeci Qgr Qaw Qah.
  Import Qecj Qeck QelH QmH QelI QelJ.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QelD.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote YmgL thin_loop_fee(YaN fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",QelJ.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match Ydr(YaN thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YliV u ->QelD.fits start.
Lemma tx_loop_reached:Yb0 QG.entry_call start YliV QelD.fee.
Proof. intros u r t k At;exact(QelD.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:Yb0 QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y4f YmgL thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];destruct(YmgL _)eqn:E;try solve[apply YdP;eapply YmgM;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=QelD.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply YdP;change(leaf_loop_fee(Ykuf YliW) (loop_part YliW)=Some price)in P.
exact(root_loop(Ykuf(site Ykue payload))_(Ykug(site Ykue payload))_ price YkuT(proj2(proj2(proj2 Ykuh)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:Yik QG.entry_call start(YaN thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaN,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykv2 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply YdP,QelJ.requests_work. }
apply YdP;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Yb0 QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yab _ _ _ D)as B.
refine(YND _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>decoder_path_funds input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End QelK.
Module QelL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgb QaXC Qa8 QJ Qgo QaO QcY Qaj QT QN QU Qc8 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZA.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route YcwS YeB s Yyb h ->Yco5 h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold YcoA,YcwS in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yhi _ _ _ Read)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yhi _ _ _ ReadN)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Yco8 entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Ygj _(@YhD F)Y5G eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybf(strlit "si")Y5G eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import GasLimit.
End QelL.
Module QelM.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgb QaXC Qa8 QJ QaV QG Qgo QT QN QU Qc8 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaXB QelL QcB QaIo QdB.
Import extra.
Definition YmgO:=Seq Y5G(Seq panLang.Skip Yyb).
Definition YmgP:=[seq_second;declaration_tail;declaration_tail;declaration_tail].
Definition YmgQ(p:prog 64):bool:=match p with|While(Cmp Less _(Var Local k)) (Seq(If _(Raise _ _)_)_) =>bool_decide(k=strlit "ntx") |_=>false end.
Definition YmgR(p:prog 64):=match p with Seq a _=>YmgQ a|_=>false end.
Lemma parents:unique_route YmgP YmgR YeB YmgO/\ YeI(Yjr YmgQ)QG.entry_call=[YmgO;Y5G] /\ forallb(Yrh YmgQ(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s Yco2=Some(ValWord w)->w<>n2w 0 ->evaluate(Yco4,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc7u s "ntx" j n w Le Cap Is Ns G V)|].
pose proof(YhZ(strlit "i")Yco4 1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhZ(strlit "ntx")Yco4 0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma seed input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmgO h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _(proj1 parents)C Root)as(st&Reach&Route).
destruct(Yco1 input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Alloc&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
rename st into s. rename Route into Path. rename Num into Count.
rewrite checked_header_scan_shape in Path;unfold YcoA,YmgP in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yhi _ _ _ Read)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yhi _ _ _ ReadN)as(w& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
destruct P4 as[_<-].
exists n;split;[change(n<=4294967296);lia|]. unfold count;split;[|exists 0;split;[lia|]].
all:unfold s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QelM.
Module QelN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXC QJ Qaf QaV QG Qgo QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QcB QaIo.
Import extra.
Import QelM.
Lemma YmgS {F} p q(s t:state 64 F):code s=Yi ->child_run p s q t ->YmgQ q=true ->Yjr YmgQ p=true.
Proof.
intros C Edge M;destruct Edge;try solve[exact M].
- cbn[Yjr];rewrite M;reflexivity.
- cbn[Yjr];rewrite M;apply orb_true_r.
- cbn[Yjr];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- exfalso;assert(false=true)by(eapply(Yb2V YmgQ(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- exfalso;assert(false=true)by(eapply(Yb2V YmgQ(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- cbn[Yjr];rewrite M;reflexivity.
- cbn[Yjr];rewrite M;apply orb_true_r.
Qed.
Theorem YmgT input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Y5G h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(I:forall q v,reached QG.entry_call start q v ->q=Y5G ->exists n,n<=2^32/\count n v).
2:{ exact(I _ _ Root eq_refl). }
clear Root h. intros q v P.
induction P as[|p s q t At IH Edge];intro Eq.
- discriminate Eq.
- subst q.
pose proof(YmgS _ _ _ _(YJ _ _ C _ _ At)Edge eq_refl)as M.
pose proof(Yc3(Yjr YmgQ)_ _ _ _ C At M)as Z.
rewrite(proj1(proj2 parents))in Z;destruct Z as[<-|[<-|[]]].
+change(child_run(Seq Y5G(Seq panLang.Skip Yyb))s Y5G t)in Edge. inversion Edge;subst;exact(seed input ctxt s0 k _ D At).
+destruct(IH eq_refl)as(n&Cap&Ns&j&Le&Is).
change(child_run(While Yco2 Yco4)s(While Yco2 Yco4)t)in Edge.
inversion Edge;subst.
match goal with E:evaluate(Yco4,_)=(?r,_),K:?r=None \/_,G:eval _ Yco2=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);exists n;split;[exact Cap|split;[exact H|exists(j+1);split;[lia|exact J]]]end.
Qed.
End QelN.
Module QelO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXC QJ QG QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaIo QQ.
Import extra.
Import QelM QelN Qbu Qap QaR Qbe Qah Qac.
Definition round_fee:=Eval vm_compute in match Ydr(fun _=>None)Yco4 with Some n=>n|None=>0 end.
Lemma row_bound F:@Yb9 F YF Yco4 round_fee.
Proof.
refine(YeF(fun _=>None)_ _ _ _).
- intros f args p sh n D Bad;discriminate.
- vm_compute;reflexivity.
Qed.
Definition YmgU:=(YF Y5G+round_fee)*4294967296.
Theorem length_price input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yb0 QG.entry_call start Y5G(YF Y5G+YmgU).
Proof.
intros D start s r t cost At Map Run Good W.
destruct(YmgT input ctxt s0 k s D At)as(n&Cap&Ns&j&Le&I).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
set(g:=Yco2). set(b:=Yco4).
unfold YmgU;eapply N.le_trans.
- refine(YnU YF g b(fun x l=>reached QG.entry_call start Y5G x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good cost W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(row_bound _(dec_clock x)z y h(path_mapped _ _ _ _ M Here)Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y5G y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(Decr&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y5G with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7u x "ntx" i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;change(n<=4294967296)in Cap;lia.
Qed.
End QelO.
Module QelP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QdW QsF QBL QB1 QDW QEM QdJC QdIq Qa4y Qmg QtU QJ Qjf Qrj Qbe QdJB QdJR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgr.
Import Qdyw.
Import QtU QecW QelO QaXC.
Definition YHu(_:exp 64)(_:prog 64):=Some YmgU.
Fixpoint scan_quote(env:mlstring->option open_cost) (p:prog 64):option open_cost:=YamF(YF p) (match p with|Dec _ _ _ q=>scan_quote env q|Seq a b=>YamE(scan_quote env a)(scan_quote env b) |If _ a b=>YamD YamC(scan_quote env a)(scan_quote env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YamE(env f)(scan_quote env q) |panLang.Call _ f _=>env f|While g b=>option_map Y4u(YHu g b) |_=>Some(Y4u 0)end).
Theorem YmgV prices env callee:(forall f,YVH prices(env f)(callee f)) ->forall p,YVH prices(scan_quote env p)(normal_quote_using YHu callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply YamH;try solve[exact(YamG prices(Some 0))|apply YamG|apply IH|apply YamJ;apply IH|apply YamK;apply IH|apply YamJ;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply YamJ;[apply Calls|apply IH].
Qed.
Definition scan_rest:N:=21500464783103105465.
Print scan_rest.
Example scan_structure:scan_quote fast_phase_open(Yh guestFn_run_attempt)=Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_cast_no_check(eq_refl(Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]))). Qed.
Theorem scan_affine vh si ph eb:normal_quote_using YHu(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(scan_rest+vh+si+ph+eb).
Proof.
pose proof(YmgV _ _ _(fast_phase_agree vh si ph eb)_ _ scan_structure)as Eq.
rewrite Eq;change(Some(scan_rest+(si+(ph+(vh+(eb+0)))))=Some(scan_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Theorem YmgW {F} root(start:state 64 F)vh si ph eb:Yb0 root start Y5G(YF Y5G+YmgU) ->Yb0 root start(Yh guestFn_nodedb_build)returning_price ->Yb0 root start YAk vh ->Yb0 root start(Yh guestFn_state_init)si ->Yb0 root start(Yh guestFn_payload_header)ph ->Yb0 root start(Yh guestFn_execute_block)eb ->Yb0 root start(Yh guestFn_run_attempt) (scan_rest+vh+si+ph+eb).
Proof.
intros Loop Db Vh Si Ph Eb;refine(YVI root start YHu(fast_phase_prices vh si ph eb)_ _ _ _(scan_affine vh si ph eb)).
2:{ unfold guestFn_run_attempt;cbv beta iota zeta delta[reached_loops Yh body];repeat split;intros j[= <-];exact Loop. }
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End QelP.
Module Qela.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ.
Import QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Import QJ QcE QcL Qc6.
Section Credit.
Context {F:Type}.
Variables C Extra:N.
Variable root:prog 64.
Variable start:state 64 F.
  Definition credits(p:prog 64) (b:N):=forall s,reached root start p s ->mapped s ->has_heap s ->forall v t k,evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YF p s=Some k ->k+C*room t+C*Extra<=b+C*room s/\has_heap t.
Lemma YmgX key sh f args q a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbF C root start body a) ->credits q b ->credits(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H v0 t k E W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:YbF C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try discriminate E.
destruct(andb _ _)eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as -> <-;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)v0 y h Qe Hw)as(X2&Z2);change(room entry)with(room z)in X2 end.
injection W as<-.
lazymatch goal with|-context[room ?w]=>change(room w)with(room y)end.
split;[nia|exact Z2].
Qed.
Lemma YmgY p q a b:falls_through p=true ->YbF C root start p a ->credits q b ->credits(Seq p q) (1+(a+b)).
Proof.
intros Fall P Q s Re M H v t k E0 W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E0 as ->_;exact(False_rect _(YiI p Fall _ _ _ L)).
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E0 Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t+C*Extra<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
  Section Chain.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable is_rest:prog 64 ->bool.
Hypothesis YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Hypothesis YIA:Yik root start prices.
Hypothesis rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->YbF C root start body n.
Fixpoint chain fuel(p:prog 64):option(N*prog 64):=match fuel with O=>None|S fuel=>if is_rest p then Some(0,p)else match p with|Seq a b=>if falls_through a then match rate_quote plain prices rate 400%nat a,chain fuel b with Some x,Some(y,r)=>Some(1+(x+y),r)|_,_=>None end else None|DecCall _ _ f _ b=>match YkUq prices rate f,chain fuel b with Some x,Some(y,r)=>Some(YF p+(x+y),r)|_,_=>None end|_=>None end end.
Lemma YmgZ fuel:forall p n r m,chain fuel p=Some(n,r) ->credits r m ->credits p(n+m).
Proof.
induction fuel as[|fuel IH];intros p n r m Q R;[discriminate Q|cbn[chain]in Q].
destruct(is_rest p);[injection Q as<- <-;rewrite N.add_0_l;exact R|].
destruct p;try discriminate Q.
- destruct(falls_through p1)eqn:Fall;[|discriminate Q].
destruct(rate_quote plain prices rate 400%nat p1)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p2)as[[y r0]|]eqn:Y;[|discriminate Q].
assert(Hn:n=1+(x+y))by congruence;assert(Hr:r=r0)by congruence;subst n r.
replace(1+(x+y)+m)with(1+(x+(y+m)))by lia.
exact(YmgY _ _ _ _ Fall(YkUr C plain prices rate root start YNA YIA rate_ok _ _ _ X)(IH _ _ _ _ Y R)).
- destruct(YkUq prices rate _)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p)as[[y r0]|]eqn:Y;[|discriminate Q].
lazymatch type of Q with Some(?u,_)=_=>assert(Hn:n=u)by congruence end;assert(Hr:r=r0)by congruence;subst n r.
lazymatch goal with|-credits ?q(?st+(x+y)+m)=>replace(st+(x+y)+m)with(st+(x+(y+m)))by lia end.
refine(YmgX _ _ _ _ _ _ _ _(IH _ _ _ _ Y R)).
exact(YZa C prices rate root start YIA rate_ok _ _ X).
Qed.
End Chain.
End Credit.
End Qela.
Module Qelb.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT Qke QaEw QhS Qab QfA.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ.
Import Qv2 Qa3 Qe7 QcN QcO QdIq Qbe.
Import string.
Import QSX QdIw QdIx Qgr QdJ8.
Import QrT Qad QcL QfM QsF QoU.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW7.
  Import Qdtt.
Import Qela Qddw Qddu QaE Qbk.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Local Abbreviation quick:=(YaN QdZd.capped_prices).
  Definition Ymga:N:=16777280.
Definition Ymgb(p:prog 64):bool:=match p with Seq(panLang.Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "sk_buf")|_=>false end.
Definition Ymgc:=Eval vm_compute in chain(Ydr quick)quick(Ybu funded_prices)Ymgb 80 init_body.
Definition tail_flat:=Eval vm_compute in match Ydr quick journal_tail with Some n=>n|None=>0 end.
Definition Ymgd:=Eval vm_compute in match Ymgc with Some(n,_)=>n+tail_flat|None=>0 end.
Print Ymgd.
Lemma Ymge:chain(Ydr quick)quick(Ybu funded_prices)Ymgb 80 init_body=Some(Ymgd-tail_flat,journal_tail).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_checked:Ydr quick journal_tail=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Local Opaque QdZd.capped_prices Ymgd tail_flat journal_tail witness_rate funded_prices.
Lemma Ymgf {F} (root:prog 64) (start:state 64 F):credits witness_rate Ymga root start journal_tail tail_flat.
Proof.
intros s R M(low&H)v t k E W.
assert(K:k<=tail_flat).
{ refine(YdP _ _ _ _(YeF _(QdZd.capped_prices_sound F)_ _ tail_checked)s _ _ _ R M E _ W);discriminate. }
destruct H as(buf&Hp&Lo&Hi).
destruct(YcxB s t buf v M Hp Hi E)as(log&stop& (_&_&_&Stop) &Gap&Span&Top).
split;[|exists 0;exists stop;split;[exact Stop|split;[apply N.le_0_l|exact Top]]].
rewrite(Yv7 s buf Hp Hi),(Yv7 t stop Stop Top).
change YP with 16777216 in Span;unfold Ymga.
assert(Rm:1+(w2n Yy-w2n stop)+16777280<=1+(w2n Yy-w2n buf))by lia.
pose proof(N.mul_le_mono_l _ _ witness_rate Rm)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Theorem Ymgg:covered_starts(fun _ _ s0 k=>credits witness_rate Ymga QG.entry_call(set_clock k s0)init_body Ymgd).
Proof.
refine(Ybn _ _ _ funded_environment);intros input ctxt s0 k Prices.
replace Ymgd with(Ymgd-tail_flat+tail_flat)by(vm_compute;reflexivity).
refine(YmgZ witness_rate Ymga _ _(Ydr quick)quick(Ybu funded_prices)Ymgb _ _ _ 80 _ _ _ _ Ymge(Ymgf _ _)).
- intros p n Q;apply YdP;exact(YeF _(QdZd.capped_prices_sound _)_ _ Q).
- intros f ps p sh m L Q;apply YdP;exact(QdZd.capped_prices_sound _ f ps p sh m L Q).
- exact Prices.
Qed.
End Qelb.
Module Qelc.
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
Import QaD QbX QT Qbp Qb1w QeA QaX QbE QQ Qac QJ QN QG Qak QhV Q8I.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb2 Qc6 Qdt QaN QcL QecT QecR Qa4y QecU.
Import finite_map.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Definition Ymgh(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Definition Ymgi:=Yauk "state_init" attempt_body.
Definition init_call:=match Ymgi with Seq a _=>a|_=>panLang.Skip end.
Definition Ymgj:=match Ymgi with Seq _ b=>b|_=>panLang.Skip end.
Definition Ymgk:=match init_call with panLang.Call _ _ a=>a|_=>[]end.
Definition Ymgl:=spine_route Ymgh Ymgj.
Lemma YklC:Ymgi=Seq init_call Ymgj/\init_call=panLang.Call(Some(None,None))(strlit "state_init")Ymgk.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ymgm:unique_route(seq_second::Ymgl)Ymgh Ymgi Yr3/\ unique_route Ymgl Ymgh Ymgj Yr3/\ spine_check Ymgl Ymgh Ymgh Ymgj=true/\ floor_ok(before_mark Ymgh Ymgj)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ymgn:exists ps,FLOOKUP Yi(strlit "state_init")=Some(ps,(init_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma Ymgo {F} f args(z y:state 64 F):evaluate(panLang.Call(Some(None,None))f args,z)=(None,y) ->exists body ls rt v mid,QJ.entry_call z f args body ls rt/\ evaluate(body,set_locals ls(dec_clock z))=(Some(panSem.Return v),mid) /\globals y=globals mid.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock z=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,set_locals ls(dec_clock z)))as[[[| | | |v|eid exn|ev]|]mid]eqn:B;try discriminate E.
exists body,ls,rt,v,mid;split;[exists vs;split;[exact Args|split;[exact L|exact Z]]|split;[exact B|]].
cbn beta iota in E;repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E;injection E as<-;reflexivity.
Qed.
Theorem Ymgp {F} (start b:state 64 F):mapped start ->reached QG.entry_call start Yr3 b ->exists i v mid,reached QG.entry_call start init_body i/\ evaluate(init_body,i)=(Some(panSem.Return v),mid) /\(has_heap mid ->room b<=room mid/\has_heap b).
Proof.
intros M R;destruct Ymgm as(U&U1&Ch&Fl).
destruct(YeO _ _ _ _ start b U(proj1 M)R)as(z&Z&q&y&Q&Edge&Rest).
pose proof(path_mapped _ _ _ _ M Z)as Mz.
rewrite(proj1 YklC)in Q,Edge,Z;injection Q as<-.
assert(Run:evaluate(init_call,z)=(None,y)).
{ inversion Edge;subst;first[assumption|exfalso;match goal with H:_=_|-_=>vm_compute in H;discriminate H end]. }
rewrite(proj2 YklC)in Run.
destruct(Ymgo _ _ _ _ Run)as(body&ls&rt&v&mid&En&E&G).
destruct Ymgn as(ps&D);destruct En as(vs&Args&L&Nz).
pose proof(Yak z _ _ _ _ _ _ _ _(proj1 Mz)D L)as ->.
exists(set_locals ls(dec_clock z)),v,mid;split;[|split;[exact E|]].
{ assert(Q:reached QG.entry_call start init_call z)by(eapply reached_child;[exact Z|apply seq_left_run]).
rewrite(proj2 YklC)in Q;eapply reached_child;[exact Q|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|exact Nz]]. }
intros H.
assert(Hy:has_heap y)by(unfold has_heap;rewrite G;exact H).
pose proof(YI _ _ _ _ Run Mz)as My.
destruct(prefix_room _ _ _ _ _ _ U1 Ch Fl My Hy Rest)as(Le&Hb).
split;[|exact Hb];unfold room in*;rewrite G in Le;exact Le.
Qed.
Lemma Ymgq {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists w e,reached QG.entry_call start Yr3 w/\reached QG.entry_call start YAk e/\globals e=globals w.
Proof.
intros M R;destruct Ylvn as(B&S&T).
destruct(YeO _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1w.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeO _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylvm as(U&Ch&Fl).
destruct(YeO _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct count_validation_path as(_&U2&_).
destruct(YeO _ _ _ _ _ _ U2(proj1 M)Visit)as(w&Rw&Steps);pose proof(path_mapped _ _ _ _ M Rw)as Mw.
destruct Steps as(q2&c2& [= <-] &Bound&_).
destruct(YlU[seq_second;seq_second;seq_second] (YkW "validate_header")_ _ _ _ _ Yno w c2 U2(proj1 Mw)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run&_).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak w _ _ _ _ _ _ _ _(proj1 Mw)Fn Look)as ->.
exists w,(set_locals ls(dec_clock w));split;[exact Rw|split;[|reflexivity]].
eapply reached_child;[exact Rw|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycq1)w YAk(set_locals ls(dec_clock w))).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
  Theorem Ymgr {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaO b ->exists e rv mid i v last,reached QG.entry_call start YAk e/\evaluate(YAk,e)=(Some(panSem.Return rv),mid) /\(has_heap mid ->room b<=room mid) /\ reached QG.entry_call start init_body i/\evaluate(init_body,i)=(Some(panSem.Return v),last) /\(has_heap last ->room e<=room last).
Proof.
intros M R.
destruct(Ylvo start b M R)as(e&rv&mid&Re&Ee&Le).
destruct(Ymgq start b M R)as(w&e2&Rw&R2&Gw).
pose proof(Ylvi _ _ _(proj1 M)R2 Re)as ->.
destruct(Ymgp start w M Rw)as(i&v&last&Ri&Ei&Li).
exists e,rv,mid,i,v,last;repeat(split;[assumption|]).
intros H;destruct(Li H)as(X&_);unfold room in*;rewrite Gw;exact X.
Qed.
End Qelc.
Module Qeld.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaP QaT Qav Qke Qac QaEw QhS Qab Qaw QcH Qb6 Qai QfA.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork.
Import Qv2 Qa3 Qe7 QcN QcO Qdq QdIq.
Import string.
Import QSX QdIw QdIx Qgr QdJ8.
Import QrT Qad Qcj Qas Qc6 QcL QsF QoU.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW7 Qa4y.
  Import Qdtt Qb2 QecR QecV.
Import Qelb Qelc Qddu Qav QIH QaV QJd QbX.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Example init_unique_check:forallb(YaG YXo Ynm)(functions guestAst)=true/\ QaV.YeI(fun p=>negb(separated YXo Ynm p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ymgs {F}(start s t:state 64 F):panSem.code start=Yi ->reached QG.entry_call start init_body s ->reached QG.entry_call start init_body t ->s=t.
Proof.
intros C A B;destruct init_unique_check as[Closed Static].
exact(YdYw _ _ Closed QG.entry_call start init_body s t C Static eq_refl A B).
Qed.
Theorem Ymgt {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start init_body u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ refine(Yld YXo start u init_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
rewrite(Yv7 u h Ph High);change(w2n Yy)with 2952790016;lia.
Qed.
  Definition Ymgu:N:=Eval vm_compute in Ymgd+Qdvx.YlmT.
Definition early_price cap:=Ymgu+witness_rate*(234880961-cap).
Print Ymgu.
Local Opaque Ymgd Qdvx.YlmT.
Theorem Ymgv cap:covered_starts(fun _ _ s0 k=> ~limited(set_clock k s0)cap ->exists si vh,si+vh<=early_price cap/\ Yb0 QG.entry_call(set_clock k s0)init_body si/\ Yb0 QG.entry_call(set_clock k s0)YAk vh).
Proof.
refine(Ybn _ _ _(Yae _ _ Ymgg(Yae _ _ Ygi YcE))).
intros input ctxt s0 k(Credit&D&Facts)Many.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaO b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(Ymgr _ b M Visit)as(e&rv&mid&i&v&last&Re&Ee&Le&Ri&Ei&Li).
destruct(Ymgt _ i M B U P Ri)as[Hi Ci].
pose proof(path_mapped _ _ _ _ M Ri)as Mi.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YaD YF init_body i)as[ki Ki].
destruct(YaD YF YAk e)as[ke Ke].
destruct(Credit i Ri Mi Hi v last ki Ei Ki)as[Xi Hl].
specialize(Li Hl).
destruct(Qdvx.YlmU input ctxt s0 k e D U P M Re _ _ _ Ee ltac:(discriminate)Ke)as[Xe He].
specialize(Le(He eq_refl)).
change(ke+Qdvw.scan_rate*room mid<=Qdvx.YlmT+Qdvw.scan_rate*room e)in Xe.
destruct(Qdto.hashes_heap _ e M B U P Re)as[Hh _].
pose proof(proj1(YeC YAk e mid _ ltac:(vm_compute;reflexivity)Me Hh Ee eq_refl))as Fall.
exists ki,ke;split;[|split].
- unfold early_price;change Ymgu with(Ymgd+Qdvx.YlmT).
change witness_rate with 1600000000000 in*;change Qdvw.scan_rate with 76590653138 in Xe;unfold Ymga in Xi.
clear -Xi Xe Li Le Ci Plenty Fall;lia.
- intros u r z j At _ E _ W;pose proof(Ymgs _ _ _(proj1 M)At Ri)as ->.
rewrite Ki in W;injection W as<-;apply N.le_refl.
- intros u r z j At _ E _ W;pose proof(Ylvi _ _ _(proj1 M)At Re)as ->.
rewrite Ke in W;injection W as<-;apply N.le_refl.
Qed.
End Qeld.
Module Qele.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QfZ Qzy QN QT QQ QJ Qah Qa3f QbX Qsl QeX QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qgr.
Import Classical_Prop.
Import QdzD Qeck.
Import QecV Qa4y QbX QedN.
Import Qeld.
  Definition full(p:prices)early block:=QelP.scan_rest+early+p Header+block.
Definition cost(p:prices)hashes block:=1+(p Main+QelK.thin_merkle+(full p hashes block+119)).
  Fixpoint intervals(p:prices) (cuts:list(N*N))hashes block:=match cuts with|nil=>cost p hashes block| (cap,small)::rest=>N.max(cost p hashes small) (intervals p rest(early_price cap)block)end.
Definition Ymgw p cuts block:=N.max(p Oversized) (intervals p cuts(p Init+Qdvx.length_price)block).
Definition early_ok(start:state 64 HostMemory)n:=exists si vh,si+vh<=n/\ Yb0 QG.entry_call start(Yh guestFn_state_init)si/\ Yb0 QG.entry_call start YAk vh.
Theorem Ymgx p cuts n:YKT p ->List.Forall(fun row=>YlwV p(fst row)(snd row))cuts ->YlqU p n ->YhxR(Ymgw p cuts n).
Proof.
unfold Ymgw;intros H Low BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(YAE input))as[Big|Fits].
{ apply(YhxS input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
eapply YhxS;[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Use:Yc9V input=true ->forall Q,covered_starts Q ->Q input ctxt s0 k).
{ intros Allowed.
unfold Yc9V in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YUi input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome). }
assert(Both:forall hashes block, (Yc9V input=true ->early_ok(set_clock k s0)hashes) -> (Yc9V input=true ->YanW QG.entry_call(set_clock k s0)(Y2Q p) ->Yb0 QG.entry_call(set_clock k s0)Yi5 block) ->j<=cost p hashes block).
{ intros hashes block Hash Bk.
assert(Try:Yb0 QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (full p hashes block)).
{ destruct(Yc9V input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(Yc9W input ctxt s0 k u D Path);congruence. }
specialize(Use eq_refl).
intros a x z l Reach M Ev Ok W.
destruct(Hash eq_refl)as(si&vh&Sum&Si&Vh).
refine(N.le_trans _(QelP.scan_rest+vh+si+p Header+block)_ _ _);[|unfold full;lia].
refine(QelP.YmgW _ _ _ _ _ _(QelO.length_price input ctxt s0 k D) (QedC.early_price input ctxt s0 k D Gas)Vh Si(Use _(H Header))_ a x z l Reach M Ev Ok W).
apply(Bk eq_refl).
- exact(Yhxa(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests)) (Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(QelK.path_merkle_phase input ctxt s0 k D) (YajC _ _ _ Try))as Whole.
exact(Yhxb(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work). }
assert(First:Yc9V input=true ->early_ok(set_clock k s0) (p Init+Qdvx.length_price)).
{ intros A;exists(p Init),Qdvx.length_price;split;[apply N.le_refl|split;[exact(Use A _(H Init))|exact(Use A _ Qdvx.YlmV)]]. }
revert First;generalize(p Init+Qdvx.length_price).
induction Low as[|[cap small]rest Low More IH];intros hashes Hash.
- apply Both;[exact Hash|intros A;exact(Use A _ BlockReady)].
- cbn[intervals]. destruct(classic(limited(set_clock k s0)cap))as[L|L].
+eapply N.le_trans;[|apply N.le_max_l]. apply Both;[exact Hash|intros A;exact(Use A _ Low L)].
+eapply N.le_trans;[|apply N.le_max_r]. apply IH;intros A;exact(Use A _(Ymgv cap)L).
Qed.
End Qele.
Module Qelf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else if bool_decide(f=strlit "st_le32")then 1%nat else if bool_decide(f=strlit "st_be32")then 1%nat else if bool_decide(f=strlit "u256_from_word")then 1%nat else if bool_decide(f=strlit "u256_is_zero")then 1%nat else if bool_decide(f=strlit "u256_bit")then 0%nat else if bool_decide(f=strlit "u256_add_carry")then 1%nat else if bool_decide(f=strlit "u256_add")then 1%nat else if bool_decide(f=strlit "u256_sub")then 2%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "u256_mul")then 2%nat else if bool_decide(f=strlit "u256_mul_full")then 4%nat else if bool_decide(f=strlit "u256_divmod")then 1%nat else if bool_decide(f=strlit "u256_div")then 1%nat else if bool_decide(f=strlit "u256_to_be32")then 1%nat else if bool_decide(f=strlit "sha256_block")then 66%nat else if bool_decide(f=strlit "sha256_pair")then 107%nat else if bool_decide(f=strlit "keccak_f1600")then 220%nat else if bool_decide(f=strlit "htab_item")then 1%nat else if bool_decide(f=strlit "fp_mul")then 20%nat else if bool_decide(f=strlit "fp_sqr")then 13%nat else if bool_decide(f=strlit "mod_half")then 1%nat else if bool_decide(f=strlit "ec_double")then 1%nat else if bool_decide(f=strlit "ec_add_affine")then 1%nat else if bool_decide(f=strlit "lst_push")then 1%nat else if bool_decide(f=strlit "stack_pop")then 1%nat else if bool_decide(f=strlit "rmd_f")then 2%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 19%nat else if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else if bool_decide(f=strlit "p256_ec_double")then 1%nat else if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else if bool_decide(f=strlit "fq_mul")then 35%nat else if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_add")then 1%nat else if bool_decide(f=strlit "bls_fp_sub")then 1%nat else if bool_decide(f=strlit "bls_fp_mul")then 22%nat else if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else if bool_decide(f=strlit "fp2_set_one")then 1%nat else if bool_decide(f=strlit "fp2_add")then 2%nat else if bool_decide(f=strlit "fp2_mul")then 1%nat else if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else if bool_decide(f=strlit "fp2_scale")then 1%nat else if bool_decide(f=strlit "fp6_sub")then 1%nat else if bool_decide(f=strlit "g1_add")then 1%nat else if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else if bool_decide(f=strlit "fn_mul")then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else if bool_decide(f=strlit "u256_sub")then 1%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "sha256_block")then 49%nat else if bool_decide(f=strlit "sha256_pair")then 79%nat else if bool_decide(f=strlit "keccak_f1600")then 137%nat else if bool_decide(f=strlit "fp_mul")then 15%nat else if bool_decide(f=strlit "fp_sqr")then 11%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 13%nat else if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else if bool_decide(f=strlit "fq_mul")then 27%nat else if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again") |Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q") |Dec x _ _ _=>bool_decide(x=strlit "left") |_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go") |_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r) |Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t) |_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid") |Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) || (bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b)) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(sparse(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qelf.
Module Qelg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qelf QdOf.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YF p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qdwa.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Import SourceDeclarations.
Local Open Scope Z_scope.
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions sourceDeclarations))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOf.guest_allow f,QdOf.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 10 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 10 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof. exact(checked_lookup fs 10 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qelg.
Module Qelh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qelf QdOf.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YF p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qdwa.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOf.guest_allow f,QdOf.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qelh.
Module Qeli.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:evaluate_decls s ds=Some t ->evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End Qeli.
Module Qelj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YF p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YF p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaW;cbn[work_layer];rewrite T,<-YaW,B.
change(YiW 0(Yog(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qelj.
Module Qelk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli Qelj.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaW;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaW;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaW,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaW,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End Qelk.
Module Qell.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qelk Qeli Qelj.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer];unfold Yan;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaW.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[YkU];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qell.
Module Qelm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli Qelj.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaW;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qelm.
Module Qeln.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli Qelj.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaW,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaW,W]].
Qed.
End Marked.
End Qeln.
Module Qelo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelf Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli Qelj Qell.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];unfold Yhk;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];unfold Yhk;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End Qelo.
Module Qelp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qelh QbY.
Local Open Scope fmap_scope.
Import Qeli Qelj Qell Qelm Qeln Qelo.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End Qelp.
Module Qelq.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qelf.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YV1 r out ->semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact Yaki|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qelq.
Module Qelr.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I Qelf.
Import panProps.
Import Qelq.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YV1 res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->YakZ k(sourceInitialState input) (strlit "main")early=YakZ(SUC k) (Yakg input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yakf k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(Yakg input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YV1 r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:YakZ cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold YakZ;rewrite early_context,D. unfold YakY;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakk _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qelr.
Module Qels.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Import Qdwa Qelg QPl.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIS _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 10 q else 0 else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 10 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 10 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 10 p1+ (if doubles x p1 then 3*award 10 p1 else 0) <=award 10 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 10 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 10 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.
Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 10 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qels.
Module Qelt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Import Qelg.
Local Opaque evaluate.
Import Qels.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+10*Z.of_N(clock(snd out))-10*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 10 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 10 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 10 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YE1 q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer charge lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yan in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 10 p=0%Z \/ (r=None/\ (award 10 p<=snd(fst(flows 10 a5 p))-10)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)10);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[YkU]in W;try solve[injection W as<-;assert(award 10 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold Yhk in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold Yhk in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=env defs ->source_work charge p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybr charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qelt.
Module Qelu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qelg.
Import SourceDeclarations.
Lemma allowance_ok:List.forallb(ok 10 a5)(functions sourceDeclarations)=true/\ fst(a5(strlit "main"))= (-5)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition unmarked_ok:=proj1 allowance_ok.
End Qelu.
Module Qelv.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3h Qky QaA Qap QG Qmo.
Open Scope N_scope.
Import ZArith.
Import QdO7 Qgr QdOf QdOg.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import Qelf Qeli Qelg Qelt Qelu.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 10 a5 entry_call))=(-14)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+14)/10.
Lemma dominates p:bare p<=YF p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:YajL input out budget ->Yknc input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaD YF entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qelt.priced_work_clock _ unmarked_ok YF dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qelt.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qels.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
End Qelv.
Module Qelw.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import loopLang pan_common.
Import loopSem pan_commonProps.
Open Scope N_scope.
Import loopProps.
  Section Clock2.
Context {a:N} {ffi_t:Type}.
Implicit Types s t:state a ffi_t.
Lemma Ymgy l r s q s' ck:cut_res l(r,s) = (q,s') ->q<>SOME TimeOut ->ck<=clock s' ->cut_res l(r,set_clock(clock s - ck)s) = (q,set_clock(clock s' - ck)s').
Proof.
unfold cut_res;destruct(IS_SOME r); [intros H _;inversion H;reflexivity|].
rewrite cut_state_set_clock. destruct(cut_state l s)as[s0|]eqn:E;cbn[OPTION_MAP]; [|intros H _;inversion H;reflexivity].
pose proof(cut_state_clock _ _ _ E)as Hc.
destruct(N.eqb_spec(clock s0)0)as[Z|Z];intros H Hq L;inversion H;subst;cbn[clock dec_clock set_clock]in L; [congruence|].
cbn[clock set_clock]. destruct(N.eqb_spec(clock s - ck)0); [lia|].
f_equal. unfold dec_clock,set_clock;cbn[clock]. f_equal. lia.
Qed.
Ltac state_eq:=unfold dec_clock,call_env,set_var,set_vars,set_globals,set_clock,set_locals,set_memory,set_ffi;cbn[clock locals globals memory mdomain sh_mdomain code be ffi base_addr top_addr];f_equal;lia.
Ltac rnt:=first[discriminate|assumption|congruence|match goal with E:cut_res _(?r,_) = (?q,_) |- ?r<>_=>eapply cut_res_not_timeout; [exact E|assumption]end].
Theorem Ymgz:forall(p:prog a)t res st ck,evaluate(p,t) = (res,st) /\ res<>SOME TimeOut ->ck<=clock st ->evaluate(p,set_clock(clock t - ck)t) = (res,set_clock(clock st - ck)st).
Proof.
enough(G:forall x:prog a*state a ffi_t,forall res st ck,evaluate x= (res,st) ->res<>SOME TimeOut ->ck<=clock st ->evaluate(fst x,set_clock(clock(snd x) - ck) (snd x)) = (res,set_clock(clock st - ck)st))by(intros p t res st ck[H1 H2];exact(G(p,t)res st ck H1 H2)).
intros x;induction x as[[p t]IH]using(well_founded_induction eval_lt_wf).
intros res st ck H Hres Left;cbn[fst snd]in*.
destruct p;unfold_eval_in H;unfold_eval.
all:repeat first[rewrite fix_clock_evaluate in H|split_nonrec H|match type of H with|evaluate _=_=>fail 1|context[evaluate ?x] =>let r:=fresh "r" in let t:=fresh "t" in let E:=fresh "Ev" in destruct(evaluate x)as[r t]eqn:E;cbn beta iota zeta in H end].
all:try match type of H with(_,_) = (_,_) =>injection H as<- <- end.
all:unfold exit_loop in Hres;cbn beta iota in Hres.
all:try(exfalso;apply Hres;reflexivity).
all:repeat match goal with|E: (?k=? 0)%N=false|- _=>let c:=fresh "C" in pose proof(proj1(N.eqb_neq _ _)E)as c;revert E end;intros.
all:repeat match goal with|E:loop_arith _ _=SOME _|- _=>let c:=fresh "C" in pose proof(loop_arith_clock _ _ _ E)as c;revert E|E:mem_store _ _ _=SOME _|- _=>let c:=fresh "C" in pose proof(mem_store_clock _ _ _ _ E)as c;revert E|E:cut_state _ _=SOME _|- _=>let c:=fresh "C" in pose proof(cut_state_clock _ _ _ E)as c;revert E|E:sh_mem_op _ _ _ _= (_,_) |- _=>let c:=fresh "C" in pose proof(sh_mem_op_clock _ _ _ _ _ _ E)as c;revert E end;intros.
all:repeat match goal with|E:evaluate _= (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E);revert E|E:cut_res _(_,_) = (_,_) |- _=>pose proof(cut_res_clock _ _ _ _ _ E);revert E end;intros.
all:cbn[dec_clock call_env set_clock set_locals set_var set_vars set_globals set_memory set_ffi clock]in Left.
all:repeat first[progress(autorewrite with clk) |progress(cbn beta iota zeta) |rewrite fix_clock_evaluate|progress(unfold exit_loop) |progress(cbn[option_map fst snd]) |match goal with|E: ?x=_|- context[?x] =>tryif is_var x then fail else lazymatch x with evaluate _=>fail|cut_res _ _=>fail|_=>rewrite E end end|match goal with| |- context[(?k - ?c=? 0)%N] =>rewrite(proj2(N.eqb_neq(k - c)0))by(state_cbn;lia)end|match goal with| |- context[evaluate(?c, ?X)] =>match goal with|Ev:evaluate(c, ?s') = (?r, ?s'') |- _=>replace X with(set_clock(clock s' - ck)s')by state_eq;let HH:=fresh "HH" in pose proof(IH(c,s')ltac:(prove_lt)r s'' ck Ev ltac:(rnt)ltac:(state_cbn;lia))as HH;cbn[fst snd]in HH;rewrite HH;clear HH end end|match goal with| |- context[cut_res ?l(?r, ?X)] =>match goal with|E:cut_res l(r, ?Y) = (?q, ?Y') |- _=>replace X with(set_clock(clock Y - ck)Y)by state_eq;rewrite(Ymgy _ _ _ _ _ ck E ltac:(rnt)ltac:(state_cbn;lia))end end].
all:try solve[first[reflexivity|f_equal;state_eq]].
Qed.
End Clock2.
End Qelw.
Module Qelx.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4F Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QdO7 QdO8 QduG QduH QdvQ Qdtv QdvT QdvW.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Ylj5).
Proof.
apply fmap_ext;intro f;unfold billed,Ylj5;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem YmhA input mem target_mem out events cap pad(base:N) : (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEN input mem)) ->Yknc input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap+pad in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,set_clock(SUC cap+ck) (metered_initial input mem base target_mem))=(r,u) /\ Yakv r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yknf input mem out events cap source_mem priced src)as(r&u0&E0&O&obs).
assert(Nt:r<>Some crepSem.TimeOut)by(intros ->;exact O).
pose proof(crepProps.evaluate_add_clock_eq _ _ _ _ pad(conj E0 Nt))as E.
set(u:=crepSem.set_clock(crepSem.clock u0+pad)u0)in*.
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YEN input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YJX s)=(r,YJX u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YJX s)t Yakr LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Yakr(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YEN input mem)))) (fromAList Ylj6)).
rewrite Yakp,simplified_billed;exact Ylj8.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yaks in run.
assert(Z:pad<=clock final).
{ rewrite<-(proj1(proj2(proj2 S)));change(pad<=crepSem.clock u0+pad);lia. }
assert(NT:nc_res r<>Some loopSem.TimeOut)by(clear - Nt;destruct r as[[]|];first[discriminate|exfalso;apply Nt;reflexivity]).
pose proof(Qelw.Ymgz _ _ _ _ pad(conj run NT)Z)as Short.
exists ck,(nc_res r),(set_clock(clock final-pad)final);split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m n,set_clock(clock(set_clock(clock(set_clock j z)+m)(set_clock j z))-n) (set_clock(clock(set_clock j z)+m)(set_clock j z))=set_clock(j+m-n)z)by reflexivity.
unfold t in Short;rewrite reset in Short.
replace(k+ck-pad)with(SUC cap+ck)in Short by(unfold k;lia);exact Short. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qelx.
Module Qely.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvQ QdwY.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qmo Qa4o Qdvd.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (YlnH input Y5s))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o Qdvd Qelx.
Definition tight cap large:=SUC cap+5*SUC large.
Lemma charged_inputs cap large:cap<=large ->covered_clock cap ->local_runs large ->Ylk7(tight cap large).
Proof.
intros Small P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(YlnN _ _ _ _ _ E O Nt)as grade.
destruct(YmhA input Y5s target_mem out events cap(large-cap)base Yalc T price src)as(extra&r&u&bound&run&outcome&trace).
cbn zeta in bound.
replace(SUC cap+(large-cap))with(SUC large)in bound by lia.
unfold tight. exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
End Qely.
Module Qelz.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qmo Qgr QdOc QdSK QdQh QdSX QdSY QdSz QdTM QGY FrameIterationWork QJ QcO Qdq Qfe.
Open Scope N_scope.
Import Qv3 QdVw QdWb QdWc QdPW QdPV QdJn QdWg.
Import QdXE QdXY QdXc QdXm QdqO QdXJ QdXK.
Definition YmhB:=replaced(replaced YlBU SystemCall small_system)Requests QdqO.requests_price.
Section StorageScans.
Hypothesis Ready:Qdsn.YlhD.
Lemma YmhC:YKT YmhB.
Proof.
refine(YD4 _ _ _ _(QdqO.requests_phase(YksV YlAc Yl1p)sharp_blob_price YlBd precise_builder_ok)).
exact(YD4 _ _ _ YlBV(small_system_phase(YksV YlAc Yl1p)sharp_blob_price YlBd precise_builder_ok)).
Qed.
Import Qdt3 Qdsv.
Definition YmhD:=replaced YmhB Withdrawals Qdsv.withdrawal_cost.
Lemma YmhE:YKT YmhD.
Proof. refine(YD4 _ _ _ _(Qdt3.withdrawal_phase YcE YeR)). exact YmhC. Qed.
Import QdtF.
Definition union_phases:=replaced(replaced YmhD StateRoot QdtF.YlhL)AccessList QdVv.Yl8e.
Lemma union_phases_ok:YKT union_phases.
Proof. exact(YD4 _ _ _(YD4 _ _ _ YmhE QdtF.state_root_low)QdVv.Yl8f). Qed.
Import Qdtn.
Definition YmhF:=replaced union_phases Merkle thin_merkle.
Lemma Ymha:YKT YmhF.
Proof. exact(YD4 _ _ _ union_phases_ok Qdtn.thin_merkle_phase). Qed.
Import Qdvi.
Definition Ymhb:=replaced YmhF Attempt(fast_attempt_rest+Qdvx.length_price).
Lemma Ymhc:YKT Ymhb.
Proof. exact(YD4 _ _ _ Ymha(YlkH _ Qdvx.YlmV)). Qed.
Import Qdw2.
Definition Ymhd:=replaced Ymhb Init QdwG.capped_state_init.
Lemma init_ok:YKT Ymhd.
Proof. exact(YD4 _ _ _ Ymhc QdwG.init_capped). Qed.
Definition Ymhe:=replaced Ymhd Main(Qdw8.short_price+Qdw7.main_tail_fixed).
Lemma Ymhf:YKT Ymhe.
Proof. exact(YD4 _ _ _ init_ok(proj2 Qdw8.startup_phases)). Qed.
Definition Ymhg:=replaced Ymhe Block Qdw2.log_block_price.
Lemma Ymhh:YKT Ymhg.
Proof. exact(YD4 _ _ _ Ymhf Qdw2.log_block_closed). Qed.
Import QdwZ Qdwp Qdwq Qa4o Qdz9 QdzA.
Definition Ymhi:=replaced(replaced Ymhg Header QdzA.YlqP)PayloadTrie Qdz9.YlqG.
Lemma Ymhj:YKT Ymhi.
Proof. exact(YD4 _ _ _(YD4 _ _ _ Ymhh QdzA.YlqR)Qdz9.YlqI). Qed.
Import QdvQ QdvP QdzB QdzC QdzD Qedi Qebh QcL QfM Qxu QejX QekN QekS Qb2 QmH.
Definition settle_rate:N:=2232000000000.
Definition Ymhk:=Eval vm_compute in match QekX.YmfH QdqO.system_flat with Some k=>k|None=>0 end.
Definition Ymhl:=Eval vm_compute in match QdJn.YkYm Ymhk with Some k=>k|None=>0 end.
Print Ymhk.
Print Ymhl.
Lemma check_ok:QekX.YmfH QdqO.system_flat=Some Ymhk.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_ok:QdJn.YkYm Ymhk=Some Ymhl.
Proof. vm_compute;reflexivity. Qed.
Definition request_fee:=200+QdWa.receipt_extra+Ymhl.
Lemma Ymhm:YAy settle_rate YvC QdqO.system_flat.
Proof.
exact(QdqO.system_paid(YksV YlAc Yl1p)sharp_blob_price YlBd precise_builder_ok).
Qed.
Lemma Ymhn:YAy settle_rate request_program request_fee.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ QdIy.covered_table QekX.YmfG) (Yae _ _ Ymhm QdWb.YlAZ))).
intros input ctxt s0 k((Env&Recent) &Sys&Scan).
exact(QdWc.requests_paid settle_rate _ _ Env Ymhk Ymhl Scan(QekX.checked_paid settle_rate _ _ Recent QdqO.system_flat Ymhk Sys check_ok)tail_ok).
Qed.
Definition live_loop:=Eval vm_compute in(4+calm_price both_iteration_flat Qekt.row_fee).
Definition pooled:=Qedh.pool(Qedi.last Ymhi)Qedd.withdrawal_cost(Y2Q Ymhi)QdqO.system_flat live_loop request_fee 15%nat YaO.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma Ymho:Qedh.pool(Qedi.last Ymhi)Qedd.withdrawal_cost(Y2Q Ymhi)QdqO.system_flat live_loop request_fee 15%nat YaO=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition spent:=Eval vm_compute in allowance+settle_rate*234880305.
Lemma small_ok:allowance+settle_rate*234880305<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition Ymhp:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print Ymhp.
Lemma Ymhq:region_quote(from_beacon spent)silent Qdw2.block_known QbX.Yi5=Some Ymhp.
Proof. vm_cast_no_check(eq_refl(Some Ymhp)). Qed.
Lemma offset_ok:1000<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem Ymhr:YlqU Ymhi Ymhp.
Proof.
apply Qedi.Ylxl.
refine(Qedi.Ylxj Ready Ymhi 234880305 settle_rate QdqO.system_flat live_loop request_fee allowance spent Ymhp QecG.YlvK ltac:(vm_compute;discriminate)Ymhm(QekS.priced_live_loop both_rate both_iteration_flat Qekt.row_fee(QekN.warm_tx_paid(YksV YlAc Yl1p)sharp_blob_price)(Qekt.warm_tx_paid(YksV YlAc Yl1p)sharp_blob_price))Ymhn Ymho small_ok offset_ok Ymhq).
Qed.
Import QedN.
Import Qele.
Import ListNotations.
Definition Ymhs cap:=allowance+settle_rate*cap.
Definition cuts:=Eval vm_compute in List.map(fun c:N=>(c,match pre_quote(Ymhs c)with Some n=>n|None=>0 end)) [66523493;114210585;148394880;172899751;190465967;203058236;212084953;218555717;223194258;226519377;228902975;230611647;231836502;232714534;233343948;233795140;234118575;234350429;234516632;234635774;234721180;234782403;234826291;234857752].
Print cuts.
Definition Ymht(x:option N) (v:N):bool:=match x with Some n=>N.eqb n v|None=>false end.
Definition Ymhu(row:N*N):bool:=let amount:=Ymhs(fst row)in andb(N.leb 1000 amount) (Ymht(pre_quote amount) (snd row)).
Lemma Ymhv:List.forallb Ymhu cuts=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ymhw(v:N) (x:option N) (price:N):andb(N.leb 1000 v) (match x with Some n=>N.eqb n price|None=>false end)=true ->1000<=v/\ x=Some price.
Proof. destruct x as[n|];rewrite Bool.andb_true_iff,N.leb_le;intros[A B];[apply N.eqb_eq in B;subst;auto|discriminate]. Qed.
Local Opaque region_quote.
Lemma Ymhx:List.Forall(fun row=>YlwV Ymhi(fst row)(snd row))cuts.
Proof.
apply List.Forall_forall;intros[cap small]InCut.
pose proof Ymhv as Valid. rewrite List.forallb_forall in Valid.
specialize(Valid _ InCut).
destruct(Ymhw(Ymhs cap) (pre_quote(Ymhs cap))small Valid)as(Gap&Eq).
unfold pre_quote,Ymhs in Eq;unfold Ymhs in Gap.
change(YlwV Ymhi cap small).
apply Qedi.Ylxk.
refine(Qedi.Ylxj Ready Ymhi cap settle_rate QdqO.system_flat live_loop request_fee allowance(allowance+settle_rate*cap)small QecG.YlvK ltac:(vm_compute;discriminate)Ymhm(QekS.priced_live_loop both_rate both_iteration_flat Qekt.row_fee(QekN.warm_tx_paid(YksV YlAc Yl1p)sharp_blob_price)(Qekt.warm_tx_paid(YksV YlAc Yl1p)sharp_blob_price))Ymhn Ymho(N.le_refl _)Gap Eq).
Qed.
Lemma Ymhy n:Qelv.budget_ticks n<=Qdwp.budget_ticks n.
Proof. unfold Qelv.budget_ticks,Qdwp.budget_ticks;lia. Qed.
Definition union_quote:=QdvP.Ylk4(Qely.tight(Qelv.budget_ticks(Qele.Ymgw Ymhi cuts Ymhp))(Qdwp.budget_ticks(Qele.Ymgw Ymhi cuts Ymhp))).
Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YXy baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;apply QdvP.Ylk5,QdvQ.clock_word_inputs,Qely.charged_inputs.
- apply Ymhy.
- intros input gas out events src ok.
apply Qelv.work_clock;intros c st k r t n D I E O W.
exact(Qele.Ymgx _ _ _ Ymhj Ymhx Ymhr input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(Qdwp.YlnQ input out events _ src(Qele.Ymgx _ _ _ Ymhj Ymhx Ymhr input gas out events src ok))as Run.
destruct(YlnT input Y5s out events _ Yalc Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in Qele.Ymgw Ymhi cuts Ymhp.
Print both_iteration_flat.
Print settle_rate.
End StorageScans.
Check lowered_literal_certificate.
End Qelz.
Module IRSnowdropLiteral.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qmo QcN QcO Qelz.
Open Scope N_scope.
Lemma late:Qdsn.YlhD.
Proof.
refine(Ybn _ _ _ Qdrf.Ylfa).
intros input ctxt s0 k H _ en u Re At;exact(H en u Re At).
Qed.
Definition Ymhz:N:=8639364577522386758548.
Theorem phase_literal_certificate:Certificate(YXy baselineSubmission Ymhz) (finite Ymhz).
Proof. exact(lowered_literal_certificate late). Qed.
End IRSnowdropLiteral.
