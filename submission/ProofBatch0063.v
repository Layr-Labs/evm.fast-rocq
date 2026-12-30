From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0043 ProofBatch0037 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0044 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0023 ProofBatch0047 ProofBatch0006 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0028 ProofBatch0039 ProofBatch0057 ProofBatch0061 ProofBatch0062 ProofBatch0051 ProofBatch0041 ProofBatch0011 ProofBatch0016 ProofBatch0019 ProofBatch0007 ProofBatch0003 ProofBatch0027 ProofBatch0024 ProofBatch0001 ProofBatch0036 ProofBatch0035 ProofBatch0045 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0033 ProofBatch0020 ProofBatch0025 ProofBatch0008 ProofBatch0059 ProofBatch0010 ProofBatch0031 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QcD0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Lemma YdGJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
YcR t bs pl rows n bo arr tx log builder msg fence first /\Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((R & C & Ix) & Handles)G H Pt Al Span Bg Tg D B K.
pose proof(YeJy s t bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)hp stop(or_intror(conj eq_refl eq_refl))G H Pt Al Span Bg Tg D B K)as Gt.
pose proof(YjGO s t bs pl rows n bo arr tx log builder msg fence first hp stop R H Pt(proj1 Span)C Ix D B K)as CI.
split;[exact Gt|split;[exact(conj(Y84 t bs pl rows n bo arr tx log builder msg fence first Gt)CI)|]].
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Fit:forall j,j<=168 ->w2n(msg+n2w j)%w=w2n msg+j)by(intros j Off;apply Yq;pose proof(w2n_lt hp);lia).
assert(Slots:forall j,j=152 \/j=160 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j J;unfold Y8;rewrite K;[reflexivity|rewrite Fit by lia;lia|].
intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Fit in Eq by lia;lia. }
unfold ordered_message_handles in *;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Handles.
Qed.
End QcD0.

Module QdmK.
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
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Import Qast QacV Qajz Qj6 Qai QQ Qat Qag6 QiN QaW.
Import QawZ.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yfn s ->lower<=clock(snd(evaluate(Yfn,s))) ->
w2n addr<scratchStart ->forall initial site args,YJ site(strlit "compute_jumpdests")args ->
YcC Yfn s(Yl7 addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaN _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(YcUc start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(Yaqc u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(Y2X(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold Yl7 in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Yfn)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaA QcD0 Qgf.
Theorem YiLM {F}(start en s t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en Yfn s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcR t bs pl rows n bo arr tx log builder msg fence first /\Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P Root Ev Cells Fr Link At Ix G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 6)Yfn Checks s t _(YN _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdGJ s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdX Yfn s(Yl7 a(memory s a))Yfn).
{ refine(YxF _ _ _(Yws a(memory s a))YZj _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold YZj in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure u z o(YN _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+ destruct p;try discriminate Direct;unfold Yl7 in *;rewrite(YbFI en u z child msg a _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QdmK.

Module QcVW.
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
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
YdX YaF en(Yl7 addr initial)YnU.
Proof.
intros M Ev Cells V Away Below.
refine(YxF _ _ _(Yws addr initial)YZj _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold YZj in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s z o(YN _ _(proj1 M)_ _ Visit)E)Val).
+ destruct p;try discriminate Direct;unfold Yl7 in *;rewrite(YbFI en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)YnU)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QaA QcD0 Qgf.
Theorem YioH {F}(en s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->
Yj en child 112=Word msg ->reached YaF en YnU s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YnU,s)=(None,t) ->YcR t bs pl rows n bo arr tx log builder msg fence first /\Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Cells Fr Link At Ix G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbD k _(Ybw k 0)YnU Checks s t _(YN _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YdGJ s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QcVW.

Module Qbej.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Theorem YfQC input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaR ex bs tx msg fence first owns ->Yah bs tx ->w2n YF<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
YeH ex floor child account storage ->Ybf ex child msg ->YG child ->
w2n bs<=w2n(Yv account) ->w2n bs<=w2n(Yv storage) ->(forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
exists top,YeH ef top child account storage /\Ybf ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(YafK input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef & We).
pose proof G as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
assert(Lef:Ybf ef child msg)by(exact(Ycye ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:YaR mark bs tx msg fence first owns)by(change(YaR(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yh5 ex mark _ _ _ _ Entry R)as Rm;pose proof(Ym7 ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YdKf mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga & La & ha & Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaR result bs tx msg fence first owns /\Ybf result child msg /\exists h,YeH result h child account storage).
{ destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[change(YaR(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(Ym7 after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(Yh5 after result _ _ _ _ Hit Ra))).
- assert(G2:YaR m bs tx msg fence first owns)by(change(YaR(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(YdKf m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(Yh5 after m _ _ _ _ Fm Ra)(Ym7 after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3 & Lz & hz & Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact A).
pose proof(Yn _ _ _ _ _ _ LocalSite Where)as At.
destruct(Yivy input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl & Rl & Ll).
pose proof(proj1(Yeo3 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaR(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(Ym7 last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(Yh5 last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr & Lr & hr & Rr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:YaR lookup bs tx msg fence first owns).
{ apply(YGD result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Ybvv result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YDx result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' & H' & _ & _ & R').
assert(Eq:hp=h')by(change(Yo result hp)in H;unfold Yo in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Ybhd input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup addr D(Yn _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(YcLj result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybf lookup child msg).
{ refine(Ycye result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low & End)|(Above & _)];[apply Old;lia|exact(High addr Above)]. }
destruct(YfE8 lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top & Rc).
exists top;exact(conj(Yh5 codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
End Qbej.

Module Qahe.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import Qbd QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import QbtI QUB QbQ Qet.
Import Qaaf QaS QbA.
Lemma YaHD {F}(s t:state 64 F)bs msg:Yx t=Yx s ->ordered_message_handles s bs msg ->ordered_message_handles t bs msg.
Proof. intros D;unfold ordered_message_handles;now rewrite(f_equal fst D:memory t=memory s). Qed.
Lemma YhA3 {F}(s t:state 64 F)name src rest bs msg ret:
mapped s ->YaG(w2n msg+176)(globals s) ->ordered_message_handles s bs msg ->
evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,mapped u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M(hp & Ptr & ML & Ceiling)Buf Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yaa hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(YaB(copy_twenty name src)rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copy)as(Names & Globals & Kept).
set(stop:=Yaa hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YP _ _ _ _ Copy Mb)|split;[|split;[exact Tail|now rewrite Exit]]].
assert(Keep:forall i,i+8<=176 ->Y8(memory u)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;rewrite(Kept _);[exact(f_equal(fun m=>m _)Mem)|left].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Buf.
Qed.
End Qahe.

Module QyH.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import Qhk Qgf Qahe QN1 QNr Qaf3.
Lemma YaIo {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
YdG s bs pl rows n bo arr tx log builder msg fence first ->w2n key+20<=w2n bs ->YdQ s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yee s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(Yh2 s t bs pl rows n bo arr tx log builder msg fence first I E D B)(YaHD s t bs msg E O)).
Qed.
End QyH.

Module QdmL.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr QaA3 Qawj.
Import QaoK QVo QPB QfU.
Import QsA Qcj QiN Qar Qbej QgW Qap Qad Qy7.
Import QbA QyH QKZ Qhk Qgf Qaaf.
Theorem Yi9x input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let base:=YR bs pl rows n bo arr tx log builder fence first in let owns:=Yag base key stop in
YaR warmed bs tx msg fence first owns ->Yee warmed bs pl rows n bo arr tx log builder msg fence first ->YdQ warmed bs tx key ->Yah bs tx ->w2n YF<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YeH warmed floor child account storage ->Ybf warmed child msg ->YG child ->
w2n bs<=w2n(Yv account) ->w2n bs<=w2n(Yv storage) ->(forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w) ->evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\YaR post bs tx msg fence first owns /\Yee post bs pl rows n bo arr tx log builder msg fence first /\exists top,YeH post top child account storage /\Ybf post child msg.
Proof.
intros D start Sys Active At U P Time base owns G(Ix & Oh)Mode Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YafK input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Call)as(End & Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(YfQC input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap) (Yh5 warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top & R & L)end.
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YbsW input ctxt s0 k sys ex ef lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry))U P Time Floor(Yh2 warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)Order eq_refl(YCQ warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Ifin end.
assert(Ordfin:ordered_message_handles ef bs msg).
{ pose proof G as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & Lim & _).
assert(Slots:forall i,i+8<=176 ->Y8(memory ef)msg i=Y8(memory warmed)msg i).
{ intros i Off;unfold Y8;rewrite Keep;[reflexivity|left;unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Oh. }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|split;[eapply(lookup_handles_data ef);[exact(conj Ifin Ordfin)|reflexivity|reflexivity|reflexivity]|];exists top;split;[eapply(Yh5 ef);[reflexivity|exact R]|exact L]]]]].
Qed.
End QdmL.

Module QcVX.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr.
Import QfU QFs QZ Qbq Qkj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qbej QgW Qcj QsA QbA.
Import QyH Qgf Qaaf.
Import Qayj Qb81 QaO4 Qawj QaG Qhk QW9.
Lemma YfGW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcR t bs pl rows n bo arr tx log builder msg fence first ->
YbdL s t hp stop ->aligned 3 hp ->w2n hp+24<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\YdQ t bs tx hp.
Proof.
intros((G & C & A & B) & O)Gt(Ptr & Gl & Obs)Al Span Dom Byte.
assert(Pt:Yo t stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof G as(h & _ & _ & _ & P & _ & _ & Bs & Tx & Fence & Msg & Hi & _);unfold Yo in P;rewrite Ptr in P;injection P as <-.
assert(Keep:forall x,w2n x+8<=w2n hp ->memory t x=memory s x)by(intros x H;apply Obs;now left).
split;[split;[split;[exact(Y84 t bs pl rows n bo arr tx log builder msg fence first Gt)|split]|]|].
- exact(YaWJ s t hp stop tx _ C Ptr Pt ltac:(lia)ltac:(lia)Dom Byte Keep).
- exact(YaDq s t bs pl rows n bo arr tx log builder msg fence first hp stop G(conj A B)Ptr Pt ltac:(lia)Dom Byte(fun x _=>Keep x)).
- assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j L;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact O.
- right;exact(Yejs s t bs pl rows n bo arr tx log builder msg fence first hp stop G A B Ptr Pt Al ltac:(lia)Dom Byte Keep).
Qed.
End QcVX.

Module Qcg1.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr.
Import QfU QFs QZ Qbq Qkj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qbej QgW Qcj QsA QbA.
Import QyH Qgf Qaaf.
Import Qayj Qb81 QaO4 Qawj QaG Qhk QW9.
Import QbJk QbF2.
Lemma YduU {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YdQ s bs tx key ->
evaluate(Yaah fee,s)=(None,t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\YdQ t bs tx key.
Proof.
intros M Fr Ev(Ix & Order)Key Run;destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & G & Words).
pose proof Ix as((hp & _ & _ & _ & H & _ & Lim & Bs & Tx & Fence & Msg & First & _) & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fit;apply Words;intro Eq;rewrite Eq in Fit;rewrite Yq in Fit by(destruct Fr as(_ & End & _);change(w2n child+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;pose proof(proj1 Fr);lia. }
destruct(YcrS s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H G Dom Byte Keep)as(It & Kt).
split;[split;[exact It|]|exact Kt].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j L;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End Qcg1.

Module QajS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Import Qg6.
Import QeR.
Import Qaaf QbA.
Theorem Yfic {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(Yj s msg 152=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Off;unfold Y8;f_equal;apply(W fence(w2n first-w2n fence));pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(L & Len & End);try assumption.
- exact(proj1(YeZ _ _)Away fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Idx.
Qed.
End QajS.

Module QdmM.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz QKZ Q0n QZy QrT QeR QayL.
Import QaG Qhk QyH Qgf QajS Qahe QsA.
Theorem YlK2 {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yaj s child 168 tab ->Yj s msg 152=Word tab ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YdQ s bs tx addr ->Ya s(strlit "addr")addr ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\YdQ t bs tx addr.
Proof.
intros M Ev(D & Slot)Field0((Rs & Cache & Idx) & Order)Mode Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tables:Yak en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycd s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yj en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxr s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(YcFn en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdD s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(Yfic en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
split;[split;[exact(conj Rt(conj(Yxr fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdD fin t _ _ FrT Ifin)))|exact(YaHD fin t bs msg(f_equal(@Yx _)FrT)Ofin)]|].
destruct Mode as[High|(Acc & Block)];[now left|right].
destruct(Yhoc en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YJd true s en _ _ eq_refl Acc) (YCK s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af & Bf).
exact(conj(YJd true fin t _ _ FrT Af)(YCK fin t _ _ FrT Bf)).
Qed.
End QdmM.

Module Qcg2.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz Q0n QZy QrT QeR QayL.
Import QaG Qhk QyH Qgf QajS Qahe QsA.
Import QU9 QdmM QKZ.
Lemma YfNn {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->YdQ s bs tx key ->Yak t bs pl rows n bo arr tx log builder msg fence first ->
evaluate(delegated_warm,s)=(None,t) ->Yee t bs pl rows n bo arr tx log builder msg fence first /\YdQ t bs tx key.
Proof.
intros M K Ev Slot Fld Ix Mode Rt Run.
destruct(YcW s t None _ _ Run)as(fn & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Rz:Yak z bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycd t z bs pl rows n bo arr tx log builder msg fence first(eq_sym Outer)Rt)).
destruct(YlK2 entry z child tab key ret bs pl rows n bo arr tx log builder msg fence first M Ev Slot Fld(lookup_handles_data s entry bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)(YCQ s entry bs tx key Mode eq_refl eq_refl eq_refl)eq_refl Rz Call)as(Iz & Kz).
split;[exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))|exact(YCQ z t bs tx key Kz(f_equal(@Yx _)Outer)(f_equal(@memaddrs _ _)Outer)(f_equal(@be _ _)Outer))].
Qed.
End Qcg2.

Module QdmN.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QaO Qco QpO QkX QaB Qhz QcZ.
Import QaA3 QbR6 QEH.
Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import QaTG Qabx QU9.
Import QbJk QgW QsA Qcd Qjc Qap QbA.
Import Q4B Qcg1 Qcg2 QKZ QyH Qgf QaG Qhk.
Theorem YiLY {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns floor hp account storage:
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 tab ->Yj copied msg 152=Word tab ->YaR copied bs tx msg fence first owns ->
(forall base len,YR bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->Yee copied bs pl rows n bo arr tx log builder msg fence first ->YdQ copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
YeH copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yo copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\(Yee warmed bs pl rows n bo arr tx log builder msg fence first /\YdQ warmed bs tx key) /\YaR warmed bs tx msg fence first owns /\(exists stop target,w2n floor<=w2n stop /\YeH warmed stop child target storage) /\forall a,YGr owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Yj8 copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(YaEU c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YCQ copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YCU,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yaj mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yo mid hp)by(unfold Yo;rewrite Gl;exact H).
assert(Rm:YeH mid floor child account storage).
{ destruct Rows as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
unfold YeH;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yhs copied mid floor account Mem Dom Byte Ra)(conj(Yhs copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:YaR mid bs tx msg fence first owns).
{ refine(YGD copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(YaXN mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(YduU mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
destruct(YdKQ mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw & _).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya3 _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(YaXN mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(YcFk paid warmed child tab key bs tx msg fence first owns(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(YduU mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip & Mp).
exact(YfNn paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(Y84 warmed bs pl rows n bo arr tx log builder msg fence first(YzY warmed bs tx msg fence first owns _ Cover Gw))Warm). }
destruct(YdKQ mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp & _).
assert(Hp:Yo paid hp)by(unfold Yo;rewrite GpGl;exact Hm).
destruct(YfNc paid warmed child tab key floor hp account storage(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_ & stop & target & Span & Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End QdmN.

Module Qcrg.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qbo0 QbmZ QtZ QgW Qcj QbA Qbg QcK Qbeg QD8 QaG QsA.
Import Qbo1 Qbo2 QaMg Qbo3 Qbo4 QiN.
Import QdmK QcVW QdmL QcVX QdmN QyH Qgf.
Theorem Yi9y input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->Yj en child 112=Word msg ->
FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YG child ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yee gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
YeH gate floor child a b ->Ybf gate child msg ->
w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->(forall f,f=168 \/f=176 ->Yf0 en(child+n2w f)%w) ->
evaluate(Ye3,gate)=(Ydq raised rv,ended) ->
Yee ended bs pl rows n bo arr tx log builder msg fence first /\exists hp acc,YeH ended hp child acc b /\Ybf ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Ig Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->YcR u bs pl rows n bo arr tx log builder msg fence first ->YeH u h child acc b ->Ybf u child msg ->exists hp,YeH ended hp child acc b /\Ybf ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(YfYy start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yad _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
assert(FinishIx:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->YcR u bs pl rows n bo arr tx log builder msg fence first ->Yee u bs pl rows n bo arr tx log builder msg fence first ->Yee ended bs pl rows n bo arr tx log builder msg fence first).
{ intros u At End Gu Iu;exact(proj2(YiLM start en u ended lower child bs pl rows n bo arr tx log builder msg fence first rv Ms(Yad _ _ _ D)U P Root Ev0 Cells Fr Link At Iu Gu End Tm)). }
destruct(YG6 gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm & key & stop & copied & last & At & Tail & Exit & Key & (Al & Gap & Obs) & Gc & Same)].
{ destruct Skip as(-> & Next & End);destruct(Finish gate floor a(Yn _ _ _ _ _ _ Guard Next)End G Rows Links)as(h & R & L);split;[exact(FinishIx gate(Yn _ _ _ _ _ _ Guard Next)End G Ig)|];exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YDx gate bs pl rows n bo arr tx log builder msg fence first child floor a b(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h & H & _ & Lim & Rh).
pose proof Obs as(Ptr & GcGl & _);assert(E:h=key)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & MsgEnd & Bound & _).
assert(E:h=key)by(change(Yo gate h)in Ph;unfold Yo in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h & _ & _ & _ & Hp & Ah & Hi & _).
assert(Hc:Yo copied stop)by(unfold Yo;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yo copied h)in Hp;unfold Yo in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:YeH copied key child a b)by(exact(YfGU gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbg.reached_byte_order _ _ _ _ At))).
pose proof(YfGT gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct(YfGW gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YzY copied bs tx msg fence first(Yag base key stop)base(fun b n O=>or_introl O)Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbg.reached_byte_order _ _ _ _ At))as(Ic & Mode).
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(YbM0 copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
pose proof(lookup_handles_data copied last bs pl rows n bo arr tx log builder msg fence first Ic Data Dom Byte)as Il.
split;[eapply(lookup_handles_data last);[exact Il|exact(f_equal(@Yx _)Exit)|exact(f_equal(@memaddrs _ _)Exit)|exact(f_equal(@be _ _)Exit)]|].
exists key,a;exact(conj(Yh5 last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(Ym7 last ended _ _(f_equal(@memory _ _)Exit)(Ym7 copied last _ _ Mem Lc))).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next & EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=Y8(memory copied)child 168).
assert(Slot:Yaj copied child 168 tab)by(split;[apply(Yca copied child 168 Mc Fr);[lia|reflexivity]|apply Ybo]).
pose proof(proj1 Lc)as Field;change(tab=Y8(memory copied)msg 152)in Field.
assert(Msg:Yj copied msg 152=Word tab)by(rewrite Field;apply Ybo).
set(owns:=Yag base key stop).
destruct(YiLY copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc(fun b n O=>or_introl O)Ic Mode ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed & fin & W & End & Back & Kw & (Iw & Mw) & Gw & (top & acc & Span & New) & Keep).
destruct(YfBK copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw & Pc).
assert(Ea:Yv acc=Yv a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(Yn _ _ _ _ _ _ At W)as Path.
destruct(Yi9x input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(Yn _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post & z & Stores & Done & Eq & Gz & Ip & t & Rz & Lz).
pose proof(Yn _ _ _ _ _ _ Guard(Yn _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:YcR post bs pl rows n bo arr tx log builder msg fence first)by(exact(YzY post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(YfNl en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(Y84 _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h & Res & Lres).
destruct(YioH en post z child bs pl rows n bo arr tx log builder msg fence first Me Ev0 Cells Fr Link Pub Ip BasePost Done)as(BaseZ & Iz).
assert(Fz:Yl end_arm=Yl z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:YcR end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaR(Yl end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(Yn _ _ _ _ _ _ Guard Next)EndArm BaseArm(Yh5 z end_arm _ _ _ _ Fz Res)(Ym7 z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final & Rfin & Lfin).
split;[eapply(FinishIx end_arm);[exact(Yn _ _ _ _ _ _ Guard Next)|exact EndArm|exact BaseArm|eapply(lookup_handles_data z);[exact Iz|exact(f_equal(@Yx _)Fz)|exact(f_equal(@memaddrs _ _)Fz)|exact(f_equal(@be _ _)Fz)]]|].
exists final,acc;auto.
Qed.
End Qcrg.

Module Qcrh.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qbej QgW Qcj QsA QbA.
Import QyH Qgf Qhk Qaaf.
Theorem Yi9G input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->Yee en bs pl rows n bo arr tx log builder msg fence first ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->(forall f,f=168 \/f=176 ->Yf0 en(child+n2w f)%w) ->
forall floor a b,YeH en floor child a b ->Ybf en child msg ->w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->
evaluate(YaF,en)=(Ydq raised rv,ended) ->exists gate z hp,reached YaF en Ye3 gate /\evaluate(Ye3,gate)=(Ydq raised rv,z) /\Yl ended=Yl z /\YcR gate bs pl rows n bo arr tx log builder msg fence first /\Yee gate bs pl rows n bo arr tx log builder msg fence first /\YeH gate hp child a b /\Ybf gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs Handles G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq raised rv,last))in Eval.
destruct(YEp raised YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros cell Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0 & len & Cover & Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Fex:Yl ex=Yl en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yx _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix & Ox).
pose proof(YbsW input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(YaIo ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->Y8(memory ef)msg j=Y8(memory ex)msg j).
{ intros j Off;unfold Y8;rewrite Word;[reflexivity|left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Ox. }
assert(R0:YeH ex low child a b)by(apply(Yh5 en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybf ex child msg)by(apply(Ym7 en ex);[change(memory(Yl ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(YfQC input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0 & Re & Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(YaVh _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yl gate=Yl ef)by(now rewrite Gp,FramePost).
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yx _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
exact(conj(Yh5 ef gate _ _ _ _ Eg Re)(Ym7 ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
End Qcrh.

Module QaXK.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Import Qaz0 QaE Qac QaK5 Qam Qc2 QhG.
Import QQ8 Qaa Qj4 QaOZ QVl Qdd QabH Qmc QiN QfU Qiy Qfc Qag QdH.
Theorem YbKO {F}(start x en entry:state 64 F)lower child rec a:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x YaX en ->Yx en=Yx x ->
reached YaX en YaF entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->Yf0 entry a.
Proof.
intros M B U P Rx T Layout Re Eq Visit Cur Above;pose proof(proj1 M)as C.
destruct(Yasz start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick.
pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YFR op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y7 en).
{ exists hp,fp,sp;split;[unfold YaL;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(Yn _ _ _ _ _ _ Rx Re)as Depth;pose proof(YN _ _ C _ _ Depth)as Ce.
destruct(YFU start en C Depth)as(_ & other & R & Init);rewrite G,Cur in R;injection R as <-.
intros q u Seen Observer;pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbFB start en u q M B Depth A Path Observer)].
destruct(YaGC en u(w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End QaXK.

Module QcVY.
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
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5 Qaiz QaL.
Import Qaop.
Import QaMH QaE Qiy QiN QaA1 Qbq.
Import QaFe.

Import asm.
Import QKy QbN QaB.
Import panLang.
Import QU9 QAg QYN Qir.
Import Qarl QaHn Qad QcP Qae Qa2 Qab QMu Q7R Qap.
Import Qast QacV Qajz Qj6 Qai QQ Qat Qag6 QiN QaW.

Import QaEW QfU QRT Qy7 QaF QaFe.
Import QaJ9 QawZ QaMg.
Import Qa2S.
Lemma YfQU {F}(en:state 64 F)child msg a:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->
forall initial p,YZj p=true ->forall s r t,reached YaF en p s ->Yl7 a initial s ->
evaluate(p,s)=(r,t) ->Yl7 a initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(Yws _ _ _ _(Ydf _(@YgZ _)p Pure s t r(YN _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;assert(Msg:forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w).
{ intros i In Bad;assert(i<=168)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Frame:forall i,List.In i[48;56;80] ->a<>(child+n2w i)%w).
{ intros i In Bad;assert(i<=80)by(repeat destruct In as[<-|In];try contradiction;lia);apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold Yl7 in *;rewrite(Yepf en s t child msg a _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YfXW {F}(en s t:state 64 F)child msg rv a:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->
Yf0 en a ->reached YaF en Yfn s ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:YdX YaF en(Yl7 a(memory s a))Yfn).
{ refine(YxF _ _ _(Yws _ _)YZj _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YfQU en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbbK en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma YfNk {F}(en s t:state 64 F)child msg a:
mapped en ->YD en child ->YdJ child ->YG child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n a<w2n child ->
reached YaF en YnU s ->evaluate(YnU,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:YdX YaF en(Yl7 a(memory s a))YnU).
{ refine(YxF _ _ _(Yws _ _)YZj _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YfQU en child msg a M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QcVY.

Module QcD1.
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
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Import QaYF.
Import QcVY.
Theorem Yipb input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
scratchStart<=w2n y<w2n child ->Yf0 en y ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136 /\memory ended y=memory gate y).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YfXW en u ended child msg rv y Me Ev Cells Fr Link Size J Ord AtF End). }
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
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YfNk en post z child msg y Me Ev Cells Fr Link Size J AtStores Done)as Dy.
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
End QcD1.

Module Qb82.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qa9n.
Import QcD1.
Theorem YfcH input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
scratchStart<=w2n y<w2n child ->Yf0 en y ->evaluate(YaF,en)=(Ydq false rv,ended) ->
memory ended y=memory en y.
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
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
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
destruct(Yipb input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first y D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(memory(Yl ended)y=memory en y);rewrite Final,Exit,Z;change(memory z y=memory en y).
rewrite Held;apply Obs;right;exact(conj(proj1 J)OrdLink).
Qed.
End Qb82.

Module Qcg3.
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
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Theorem Yio8 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
Yf0 en(child+n2w 112)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 32=Yj gate msg 32 /\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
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
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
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
End Qcg3.

Module QbW2.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qcg3.
Theorem Yhfp input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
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
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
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
destruct(Yio8 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Recipient & _).
change(Yj(Yl ended)msg 32=Yj en msg 32);rewrite Final,Exit,Z;change(Yj z msg 32=Yj en msg 32);rewrite Recipient;unfold Yj;apply Obs;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbW2.

Module QcD2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QaO Qco QpO QkX QaB Qhz.
Import QaA3 QbR6 QEH.
Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j Qap.
Import QaTG Qabx QU9.
Import QgZ Qbq QcZ Qbh QiV QbA.
Lemma YgV6 {F}(s t:state 64 F)child fee:
mapped s ->YG child ->YD s child ->fee<dimword 64 ->evaluate(Yaah fee,s)=(None,t) ->
Ybh t child 64+fee=Ybh s child 64.
Proof.
intros M Fr Ev Fit Run.
destruct(YcW s t None _ _ Run)as(b & ls & sh & v & u & (vs & Args & Lookup & _) & Call & Frame & _).
change(Some[ValWord(n2w fee)]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M),Yagr in Lookup;injection Lookup as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(A:Ya entry(strlit "amount")(n2w fee))by(unfold entry,Ya;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yj s child 64)as[before]eqn:Gas.
pose proof(Y45 entry u child before(n2w fee)v Ev A
(YeC entry child 64 before Ev(Yca s child 64 M Fr ltac:(lia)eq_refl)Gas)Call)as(after & Paid & Eq).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)Frame).
unfold Ybh;rewrite Gas;unfold Yj;rewrite Mem,Paid;rewrite w2n_n2w,N.mod_small in Eq by exact Fit;exact Eq.
Qed.
Theorem YfYE {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 tab ->Yj copied msg 152=Word tab ->YaR copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\exists fee,(fee=100 \/fee=3000) /\Ybh warmed child 64+fee=Ybh copied child 64 /\Yj warmed child 192=Yj copied child 192.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root Yj8 copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YA4 _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(YaEU c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YCU,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yaj mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:YaR mid bs tx msg fence first owns).
{ refine(YGD copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya3 _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
assert(C64:Ybh mid child 64=Ybh copied child 64)by(unfold Ybh,Yj;rewrite Mem;reflexivity).
assert(Sep:forall j,List.In j[64;192] ->YGr owns(child+n2w j)%w).
{ intros j J;right;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top;change(2952790016<=w2n child)in Low;change(2952790016<=w2n(child+n2w j)%w);destruct J as[<-|[<-|[]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Apart:forall i,List.In i[64;184] ->(child+n2w 192)%w<>(child+n2w i)%w).
{ intros i[<-|[<-|[]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
destruct(negb _)in Branch.
- destruct(YaXN mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
exists 100;split;[now left|split].
+ rewrite <-C64;exact(YgV6 mid warmed child 100 Mm Fr Em ltac:(change(100<18446744073709551616);lia)Branch).
+ destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid).
unfold Yj;rewrite(Paid _(Apart 64 ltac:(cbn;auto)) (Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
- destruct(Ya3 _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(YaXN mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(YcFk paid warmed child tab key bs tx msg fence first owns(YP _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
exists 3000;split;[now right|split].
+ rewrite <-C64;unfold Ybh,Yj at 1;rewrite(Keep _(Sep 64 ltac:(cbn;auto)));exact(YgV6 mid paid child 3000 Mm Fr Em ltac:(change(3000<18446744073709551616);lia)Fee).
+ destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid).
unfold Yj;rewrite(Keep _(Sep 192 ltac:(cbn;auto))),(Paid _(Apart 64 ltac:(cbn;auto))(Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
Qed.
End QcD2.

Module QcD3.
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
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Import QaYF.
Import QcD2 QiV Qbh.
Theorem Yio0 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
(forall j,List.In j[64;192] ->Yf0 en(child+n2w j)%w) ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybh ended child 64+fee=Ybh gate child 64 /\Yj ended child 192=Yj gate child 192.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Orders Handle Run.
assert(Safe:forall i,List.In i[64;192] ->YVk i)by(intros i[<-|[<-|[]]];unfold YVk;cbn;intuition lia).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall i,List.In i[64;192] ->Yj ended child i=Yj u child i).
{ intros u Edge E i J;exact(YaNR en u ended child msg rv i Me Ev Cells Fr Link Size(Safe i J)(Orders i J)Edge E). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exists 0;split;[now left|split];[unfold Ybh;rewrite(Fin gate(Yn _ _ _ _ _ _ At Visit)End 64 ltac:(cbn;auto));lia|exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End 192 ltac:(cbn;auto))].
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
pose proof(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as Final.
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YfYE copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & fee & Fee & Debit & Spill).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Below:forall j,List.In j[64;192] ->scratchStart<=w2n(child+n2w j)%w).
{ intros j[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Suffix:forall j,List.In j[64;192] ->Yj ended child j=Yj warmed child j).
{ intros j J;rewrite(Final j J);change(Yj(Yl end_arm)child j=Yj warmed child j);rewrite Frame,Eq,Back;change(Yj z child j=Yj warmed child j).
rewrite(YaNs en post z child msg j Me Ev Cells Fr Link Size(Safe j J)AtStores Done).
unfold Yj;apply Wcode;right;exact(conj(Below j J)(Orders j J)). }
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall j,List.In j[64;192] ->Yj copied child j=Yj gate child j).
{ intros j J;unfold Yj;apply Wcopy;right;change(w2n Yy)with scratchStart in Hi.
pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey).
change(w2n Yy)with scratchStart in Limit;pose proof(Below j J);lia. }
exists fee;split;[now right|split].
+ unfold Ybh in *;rewrite(Suffix 64 ltac:(cbn;auto)),<-(Copy 64 ltac:(cbn;auto));exact Debit.
+ rewrite(Suffix 192 ltac:(cbn;auto)),Spill;exact(Copy 192 ltac:(cbn;auto)).
Qed.
End QcD3.

Module QdmO.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QU9 Qajm Qb1R Qj6 Qm7 Qpp Qbk9.
Import QFK Qhz QbyR Qak QZ QcZ Qbq Qbh QWu.
Lemma YgRH {F}(s t:state 64 F)child n err:
mapped s ->YG child ->YD s child ->n<dimword 64 ->
evaluate(Yaah n,s)=(Some(Exception(strlit "EvmErr")err),t) ->Ybh s child 64<n.
Proof.
intros M Fr Ev Fit E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(rewrite(proj1 M);exact(gas_fee_lookup false)).
destruct(YlE5 s t(strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(Yh guestFn_charge_gas)_ err Fn eq_refl E)as(z & Call & _).
set(en:=unary_entry s(strlit "amount")(n2w n))in *.
destruct(Yj s child 64)as[bal]eqn:Bal.
pose proof(YeC en child 64 bal Ev(Yca s child 64 M Fr ltac:(lia)eq_refl)Bal)as Read.
rewrite evaluate_eqn in Call;cbn[Yh guestFn_charge_gas body evaluate_body]in Call.
unfold Yf3,Ya7,Yfl in Read;rewrite Read in Call;destruct(bool_decide _)in Call;[|discriminate].
lazymatch type of Call with context[evaluate(Seq ?p ?q,?st)]=>set(stage:=st)in *;destruct(evaluate(Seq p q,stage))as[r last]eqn:Run in Call;injection Call as -> _;
pose proof(Yb7A p q stage last err(proj1 M)(YbV4 q eq_refl)Run)as Guard end.
assert(B:Ya stage(strlit "gl")bal /\Ya stage(strlit "amount")(n2w n))by(unfold stage,en,unary_entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct B as(G & Cost);rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite G,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
unfold Ybh;rewrite Bal;rewrite w2n_n2w,N.mod_small in Guard by exact Fit.
destruct(N.ltb_spec(w2n bal)n);[assumption|];cbn in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;discriminate.
Qed.
Lemma Ykpk {F}(copied last:state 64 F)err child:
mapped copied ->YG child ->YD copied child ->evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
Ybh copied child 64<3000.
Proof.
intros M Fr Ev Run;pose proof(proj1 M)as C;rewrite(proj1 cold_access_shape)in Run.
destruct(YbGl _ _ _ _ _ _ _ _ _ _ C(Yhw(strlit "is_warm_address")eq_refl) (reached_root _ copied)Run)as(vs & b & ls & rt & v & z & fin & Args & Look & _ & Test & _ & Tail & Exit).
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(YaEU c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Cm:code mid=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(Yb7A _ _ mid fin err Cm(YbV4 Yjb eq_refl)Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Em:YD mid child)by(unfold YD;rewrite(f_equal snd Data:globals mid=globals copied);exact Ev).
assert(Vm:mapped mid)by(split;[exact Cm|change(memaddrs z=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Test));exact(proj2 M)]).
assert(Eq:Ybh mid child 64=Ybh copied child 64)by(unfold Ybh,Yj;rewrite(f_equal fst Data:memory mid=memory copied);reflexivity).
destruct(negb _)in Branch.
- pose proof(YgRH mid fin child 100 err Vm Fr Em ltac:(change(100<18446744073709551616);lia)Branch);lia.
- pose proof(YgRH mid fin child 3000 err Vm Fr Em ltac:(change(3000<18446744073709551616);lia)(Yb7A _ _ mid fin err Cm(YbV4 delegated_warm eq_refl)Branch));lia.
Qed.
End QdmO.

Module QcVZ.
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
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Import QaYF.
Import QcD2 QiV Qbh.
Import QdmO.
Theorem YgRF {F}(gate ended:state 64 F)child rv bs tx msg fence first owns:
mapped gate ->YG child ->YaR gate bs tx msg fence first owns ->Yc8 gate child msg ->
evaluate(Ye3,gate)=(Ydq true rv,ended) ->Ybh gate child 64<3000.
Proof.
intros M Fr G Handle Run.
destruct(YG6 gate ended true rv bs tx msg fence first owns M G Run)
as[(Bad & _)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)];[discriminate|].
destruct(YKy gate copied child bs tx msg fence first owns key stop Fr G Handle Obs)as(tab & Ec & _).
pose proof(Ykpk copied last rv child(path_mapped _ _ _ _ M Where)Fr Ec Rest)as Bound.
pose proof G as(hp & old & fresh & warm & Hptr & _).
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
unfold Ybh,Yj in *;rewrite Wcopy in Bound;[exact Bound|right].
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey).
change(w2n Yy)with scratchStart in Limit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcVZ.

Module Qcri.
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
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qa9n.
Import QcD3 QiV Qbh.
Import Q9N QcVZ.
Theorem Yhfo input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
(forall j,List.In j[64;192] ->Yf0 en(child+n2w j)%w) ->evaluate(YaF,en)=(Ydq raised rv,ended) ->
if raised then Ybh en child 64<3000 else exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybh ended child 64+fee=Ybh en child 64 /\Yj ended child 192=Yj en child 192.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord Orders Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq raised rv,last))in Eval.
destruct(YEp raised YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(YaVh _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|];exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct raised.
- pose proof(YgRF gate z child rv bs tx msg fence first base(path_mapped _ _ _ _ Me Site)Fr Gg Handle R)as Short.
unfold Ybh,Yj in Short;rewrite Obs in Short;[exact Short|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|apply Orders;cbn;auto]].
- destruct(Yio0 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Orders Handle R)as(fee & Fee & Debit & Spill).
assert(Origin:forall j,List.In j[64;192] ->Yj gate child j=Yj en child j).
{ intros j J;unfold Yj;apply Obs;right;split;[destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact(Orders j J)]. }
assert(E:memory ended=memory z).
{ change(memory(Yl ended)=memory z);now rewrite Final,Exit,Z. }
exists fee;split;[exact Fee|split].
+ unfold Ybh in *;unfold Yj at 1;rewrite E;rewrite <-(Origin 64 ltac:(cbn;auto));exact Debit.
+ unfold Yj at 1;rewrite E;change(Yj z child 192=Yj en child 192);rewrite Spill;exact(Origin 192 ltac:(cbn;auto)).
Qed.
End Qcri.

Module Q9c.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Yczl:=discard "memcpy"[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")].
Definition YkMT:prog 64:=Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 152)])(Var Local(strlit "n")).
Definition YdSG:=Seq YkMT(panLang.Return(panLang.Const(n2w 0))).
Definition Ybj4:=Seq Yczl YdSG.
Definition Ybj3:=match Yh guestFn_set_retdata with Seq _ p=>p|_=>panLang.Skip end.
Definition YaRg:=match Ybj3 with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Example retdata_tail_site:Ybj3=Dec(strlit "cap")One(Ya7(strlit "ev")216)
(Dec(strlit "dst")One(Ya7(strlit "ev")144)(Seq YaRg Ybj4)).
Proof. reflexivity. Qed.
Example retdata_publish_quote:Ybsd YI 0 YdSG=Some 8.
Proof. vm_compute;reflexivity. Qed.
Theorem YgVq {F}(s t:state 64 F)ev dst len rv k:
code s=Yi ->YD s ev ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(Ybj4,s)=(Some(panSem.Return rv),t) ->source_work YI Ybj4 s=Some k ->
k<=51+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev D N Fit Room E W.
destruct(Yax6 _ _ _ _ _ _(fun st en v Run=>YlT Yczl eq_refl st en v Run)E W)
as(u & i & j & Copy & I & Rest & J & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
pose proof(Qee.copy_call_range s u(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))dst(w2n len)C D ltac:(rewrite n2w_w2n;exact N)Fit Room Copy)as Bytes.
pose proof(QfZ.Ycjk s(Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))(w2n len)C ltac:(rewrite n2w_w2n;exact N)Fit None u i Copy ltac:(discriminate)I)as Price.
pose proof(YZv YI 0 YdSG 8 retdata_publish_quote u j Cu J)as Tail.
assert(Keys:forall key,FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intro key;exact(YbD key _(Ybw key 3)Yczl ltac:(vm_compute;reflexivity)s u None C Copy). }
destruct(YxW _ _ _ _ Copy)as(Loc & _).
destruct(YcM _ _ _ _ _ _ Rest)as(v & Put & End).
apply YoG in End;subst t.
destruct(Ybi _ _ _ _ Put)as(_ & G).
assert(Eu:YD u ev)by(unfold YD;rewrite Keys;exact Ev).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Loc;exact N).
destruct(YbE u v _(Var Local(strlit "n"))_ len(Ydy u _ ev 152 Eu)Nu Put)as(_ & Len & Other).
split;[change(i<=4+(38+96*(w2n len/8+w2n len mod 8)))in Price;lia|].
cbn[empty_locals set_locals globals memory];split;[intro key;rewrite G;apply Keys|split;[exact Len|intros a Out Miss;rewrite Other by exact Miss;apply Bytes;exact Out]].
Qed.
End Q9c.

Module Qb2i.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import Qa0 QnG Qee Qbc.


Lemma YkM5 {F}(s t:state 64 F)ev rec tail dst src len base n:
code s=Yi ->Yi9 ev rec tail ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
w2n base+n<=w2n rec ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo D N Before Run a A;pose proof(proj1(Yag3 _ _ _ Geo))as Room.
pose proof(proj1(proj2 Geo))as Gap.
apply(copy_call_range s t dst src len base n C D N ltac:(lia)ltac:(lia)Run);right.
lia.
Qed.
End Qb2i.

Module QQ9.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QnG.
Import Qb2i Q4S QcJ QiG QuS Qa0 QaC.
Import Qee Qbc.
Definition Ywl {F}(s:state 64 F)(floor roof:N):=exists size,
Ya s(strlit "out_size")size /\forall len,eval s(Ykx 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,
eval s(Ya7(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off /\
floor<=w2n(base+off)%w /\w2n(base+off)%w+copied<=roof.
Theorem Yao7 {F}(s t:state 64 F)floor roof:
code s=Yi ->roof+32<dimword 64 ->Ywl s floor roof ->
evaluate(YrJ,s)=(None,t) ->
forall a,w2n a+8<=floor \/roof<=w2n a ->memory t a=memory s a.
Proof.
intros C Fit(size & Size & Window)Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(Ykx 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(Yhm _ _ _ Read)as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min")with(YbPw true)in Look.
pose proof(YbZ9 true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Ycas in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@YBX F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YVb true size len)in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in *.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yl st=Yl s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite Ya9i;reflexivity).
specialize(Window len eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & Lo & W)].
+ change(N.min(w2n size)(w2n len)=0)in Z;rewrite Z in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ya7(strlit "ev")24)=Some(ValWord base))by(change(eval(Yl st)(Ya7(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yi)by(change(code(Yl st)=Yi);rewrite Fr;exact C).
pose proof(Yapq st(Ya7(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(Qee.copy_call_range st u _(Ya7(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Dst);[rewrite n2w_w2n;exact A|lia|lia|exact Body|lia].
Qed.
End QQ9.

Module Q7k.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Definition Ya8D:exp 64:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)).
Definition Yb9h:exp 64:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "n")).
Lemma Yg7S {F}(s:state 64 F)g yes q k:
eval s g=Some(ValWord(n2w 0)) ->source_work YI q s=Some k ->
source_work YI(Seq(If g yes panLang.Skip)q)s=Some(3+operand_steps g+k).
Proof.
intros G W;assert(Skip:evaluate(If g yes panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. }
rewrite Ybn;cbn[work_layer];rewrite Skip,G.
change(Ylp 1(Yto(Some((1+operand_steps g)+1))(work_layer YI(source_work YI)q s))=Some(3+operand_steps g+k)).
rewrite <-Ybn,W.
change(Some(1+((1+operand_steps g+1)+k))=Some(3+operand_steps g+k));f_equal;lia.
Qed.
Theorem Ye2h {F}(s t:state 64 F)ev dst cap len rv k:
code s=Yi ->YD s ev ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_set_retdata)s=Some k ->
k<=73+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
assert(Z:eval s Ya8D=Some(ValWord(n2w 0))).
{ cbn[Ya8D eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
lazymatch type of E with _=>change(evaluate(Seq(If Ya8D Ybpe panLang.Skip)Ybj3,s)=(Some(panSem.Return rv),t))in E end.
apply(YabB _ _ _ _ _ _ Z)in E.
rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & EC & R & ->).
rewrite Cap in EC;injection EC as <-.
set(sc:=set_var(strlit "cap")(ValWord cap)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & ED & Run & ->).
change(eval s(Ya7(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
set(sd:=set_var(strlit "dst")(ValWord dst)sc)in *.
assert(D:Ya sd(strlit "dst")dst /\Ya sd(strlit "n")len /\Ya sd(strlit "cap")cap)
by(unfold sd,sc,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(D & N' & B).
assert(G:eval sd Yb9h=Some(ValWord(n2w 0))).
{ cbn[Yb9h eval];rewrite B,N';cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_ge _ _)Reuse);reflexivity. }
apply(YabB _ _ Yb9h _ _ _ G)in Run.
destruct(YaQ YI Ybj4 sd)as(j & J).
destruct(YgVq sd b ev dst len rv j C Ev D N' Fit Room Run J)as(Price & Results).
split;[|exact Results].
unfold YaRg,Ybj3 in Run || idtac.
let yes:=eval cbv[YaRg Ybj3 Yh guestFn_set_retdata body]in YaRg in lazymatch yes with If _ ?a _=>pose proof(Yg7S sd Yb9h a Ybj4 j G J)as EJ end.
change(source_work YI(Seq YaRg Ybj4)sd=Some(6+j))in EJ.
destruct(YaQ YI Ybj3 s)as(h & H).
assert(PriceH:h=10+(6+j)).
{ rewrite retdata_tail_site in H.
destruct(YaKm _ _ _ _ _ _ _ _ E H)as(c & x & v & EC & R1 & V & ->);rewrite Cap in EC;injection EC as <-.
destruct(YaKm _ _ _ _ _ _ _ _ R1 V)as(d & y & w & ED & R2 & W2 & ->).
change(eval s(Ya7(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
change(source_work YI(Seq YaRg Ybj4)sd=Some w)in W2;rewrite EJ in W2;injection W2 as <-;change(5+(5+(6+j))=10+(6+j));lia. }
lazymatch type of W with _=>change(source_work YI(Seq(If Ya8D Ybpe panLang.Skip)Ybj3)s=Some k)in W end.
lazymatch type of W with context[If _ ?yes _]=>pose proof(Yg7S s Ya8D yes Ybj3 h Z H)as K end.
rewrite K in W;injection W as <-;change(6+h<=73+96*(w2n len/8+w2n len mod 8));lia.
Qed.

Import Qyl Qnr QQ9.
Theorem YczH {F}(s t:state 64 F)ev dst cap len k:
code s=Yi ->YD s ev ->eval s(Ykx 128)=Some(ValWord len) ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->eval s(Ya7(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(Yn7,s)=(None,t) ->source_work YI Yn7 s=Some k ->
k<=82+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ Yj t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
destruct(YBG _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Body & J & -> & ->).
change(extra.OPT_MMAP(eval s)[Ykx 120;Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Ykx 120))as[v|]eqn:P in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Ye2h en z ev dst cap len rv j C Ev eq_refl Cap Dst NZ Reuse Fit Room Body J)as(Price & Frame)end.
split;[change(9+j<=82+96*(w2n len/8+w2n len mod 8));lia|exact Frame].
Qed.
End Q7k.

Module QbfM.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Definition YgVk:prog 64:=panLang.Call(Some(Some(Local,strlit "dst"),None))(strlit "alloc")
[QU.increment(strlit "n")(n2w 8)].
Definition YgVp i k:prog 64:=panLang.Store(Yfl(strlit "ev")i)(Var Local k).
Definition Y7P hp len:=Yaa hp(len+n2w 8)%w.
Theorem YkMO {F}(s t:state 64 F)hp len:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->w2n len+32<dimword 64 ->
evaluate(YgVk,s)=(None,t) ->
let stop:=Y7P hp len in
Ya t(strlit "dst")hp /\ Ya t(strlit "n")len /\ memory t=memory s /\
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yy.
Proof.
intros C HP Lim Len Fit E stop;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & sh & out & u & Args & L & Call & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ybc s _ _ _ Len)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en u(len+n2w 8)%w out C eq_refl Call)as(base & P & Ext & Max & -> & Mem & G)end.
change(Yo s base)in P;unfold Yo in P,HP;rewrite HP in P;injection P as <-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len|].
split;[exact Mem|split;[exact G|specialize(Ext Lim);rewrite Yq in Ext by lia;unfold stop,Y7P;lia]].
Qed.
Example retdata_grow_shape:YaRg=If Yb9h
(Seq YgVk(Seq(YgVp 144(strlit "dst"))(YgVp 216(strlit "n"))))panLang.Skip.
Proof. reflexivity. Qed.
Theorem YiSq {F}(s t:state 64 F)ev hp len cap:
code s=Yi ->YD s ev ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "n")len ->Ya s(strlit "cap")cap ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
w2n ev+280<=dimword 64 ->evaluate(YaRg,s)=(None,t) ->
let stop:=Y7P hp len in
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n Yy /\
Ya t(strlit "dst")hp /\Ya t(strlit "n")len /\ Yj t ev 144=Word hp /\Yj t ev 216=Word len /\
(forall a,a<>(ev+n2w 144)%w ->a<>(ev+n2w 216)%w ->memory t a=memory s a).
Proof.
intros C Ev HP Lim N Cap Small Fit Room E stop.
assert(G:eval s Yb9h=Some(ValWord(n2w 1))).
{ cbn[Yb9h eval];rewrite Cap,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_lt _ _)Small);reflexivity. }
rewrite retdata_grow_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn iota in E.
destruct(Ya3 _ _ _ _ E)as(u & Alloc & Stores).
destruct(Ya3 _ _ _ _ Stores)as(v & Ptr & Count).
destruct(YkMO s u hp len C HP Lim N Fit Alloc)as(D & Nu & Mu & Gu & Bounds).
assert(Eu:YD u ev)by(unfold YD;rewrite Gu,FLOOKUP_UPDATE;exact Ev).
destruct(YbE u v _(Var Local(strlit "dst"))_ hp(Ydy u _ ev 144 Eu)D Ptr)as(_ & P & Other).
destruct(Ybi _ _ _ _ Ptr)as(Lv & Gv).
assert(Ev':YD v ev)by(unfold YD;rewrite Gv;exact Eu).
assert(Nv:Ya v(strlit "n")len)by(unfold Ya;rewrite Lv;exact Nu).
destruct(YbE v t _(Var Local(strlit "n"))_ len(Ydy v _ ev 216 Ev')Nv Count)as(_ & S & Other').
destruct(Ybi _ _ _ _ Count)as(Lt & Gt).
split;[now rewrite Gt,Gv,Gu|split;[exact Bounds|]].
split;[unfold Ya;rewrite Lt,Lv;exact D|split;[unfold Ya;rewrite Lt;exact Nv|]].
split;[unfold Yj;rewrite Other';[exact P|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|].
split;[exact S|intros a X Y;now rewrite Other',Other,Mu by assumption].
Qed.
End QbfM.

Module QahF.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Definition Yevr {F}(s t:state 64 F)ev hp len:=
let stop:=Y7P hp len in
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s|+(strlit "heap_ptr",ValWord stop))key) /\
w2n hp+w2n len+8<=w2n stop<=w2n Yy /\
Yj t ev 144=Word hp /\Yj t ev 152=Word len /\Yj t ev 216=Word len /\
(forall a,(w2n a+8<=w2n hp \/ w2n hp+w2n len<=w2n a) ->
(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
Theorem YcnE {F}(s t:state 64 F)ev hp len cap rv:
code s=Yi ->YD s ev ->Yo s hp ->w2n hp<=w2n Yy ->
w2n Yy<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "n")len ->
eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Yevr s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
assert(NZ:len<>n2w 0)by(intro Eq;subst len;change(w2n cap<0)in Grow;lia).
assert(Z:eval s Ya8D=Some(ValWord(n2w 0)))by(cbn[Ya8D eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If Ya8D Ybpe panLang.Skip)Ybj3,s)=(Some(panSem.Return rv),t))in E.
apply(YabB _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & x & EC & R & ->);rewrite Cap in EC;injection EC as <-.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Ydl YaRg Ybj4 entry b rv(fun a b v Run=>Yih YaRg eq_refl a b _ Run)Body)as(u & Put & Tail).
assert(B:Ya entry(strlit "n")len /\Ya entry(strlit "cap")cap)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YiSq entry u ev hp len cap C Ev H Lim(proj1 B)(proj2 B)Grow Fit Room Put)
as(G & Bound & D & Nu & Ptr & Size & Before).
assert(Eu:YD u ev)by(unfold YD;rewrite G,FLOOKUP_UPDATE;exact Ev).
destruct(YaQ YI Ybj4 u)as(k & W).
destruct(YgVq u b ev hp len rv k(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu D Nu Fit ltac:(pose proof(w2n_lt(Y7P hp len));lia)Tail W)
as(_ & Keys & Len & After).
assert(Slots:forall i,List.In i[144;216] ->Yj b ev i=Yj u ev i).
{ intros i[<-|[<-|[]]];apply After;try(right;rewrite Yq by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Yevr;split;[intro key;cbn[set_locals globals];rewrite Keys,G;reflexivity|split;[exact Bound|]].
split;[change(Yj b ev 144=Word hp);rewrite Slots by(cbn;auto);exact Ptr|split;[exact Len|]].
split;[change(Yj b ev 216=Word len);rewrite Slots by(cbn;auto);exact Size|].
intros a Out Away;change(memory b a=memory entry a);rewrite After by(auto;apply Away;cbn;auto);apply Before;apply Away;cbn;auto.
Qed.
Theorem YacS {F}(s t:state 64 F)ev hp len cap:
code s=Yi ->YD s ev ->Yo s hp ->w2n hp<=w2n Yy ->
w2n Yy<=w2n ev ->w2n ev+280<=dimword 64 ->
eval s(Ykx 128)=Some(ValWord len) ->eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(Yn7,s)=(None,t) ->Yevr s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
destruct(YaQ YI Yn7 s)as(k & W).
destruct(YBG _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Run & J & -> & _).
change(extra.OPT_MMAP(eval s)[Ykx 120;Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Ykx 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(YcnE en z ev hp len cap rv C Ev H Lim High Room eq_refl Cap Grow Fit Run)end.
Qed.
End QahF.

Module QaZQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Lemma YcJE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i Hi;apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart;lia.
Qed.
Theorem YcgS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YcJE s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(YcJE s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(YcJE s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End QaZQ.

Module Ql3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Lemma YQG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yee s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt & Cache & Idx) & Handles)Keys D B Keep.
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YcgS s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]]|].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Off;unfold Y8;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Ql3.

Module Qav5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QgR Qab.
Import Qa7 Qa1O QaG QgW Qcj.
Import QdN.
Import Ql3 Qgf.
Lemma Ye8U {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first:
Ydv Y5Y f=true ->mapped s ->YD s ev ->YG ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(YvH _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y3P ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YAI p en ev _ _ addr(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(Yzm k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yao _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Ypy;try exact Fr;lia.
Qed.
Lemma YeR0 {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YD s ev ->YG ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
exact(proj2(proj2(YDF s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YNo s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read);now rewrite(proj1(YDF s t ev sp rv Ev Read Run)).
+ now rewrite(f_equal snd(YNo s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Ypy;try exact Fr;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Lemma YeUu {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yvk k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all: destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Ypy;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(Yczw s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qav5.

Module Qm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import QyH Qgf Qav5.
Definition Yd0 {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
Ya0 s ev rec /\Yee s bs pl rows n bo arr tx log builder msg fence first.
Lemma Yjw {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
Yl t=Yl s ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Frame(Stack & G).
assert(E:Yx t=Yx s)by(change(Yx(Yl t)=Yx(Yl s));now rewrite Frame).
split;[exact(YhF s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))].
Qed.
Lemma YaHP {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(Stack & G);split;[exact(YhF s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E D B)].
Qed.
Lemma Yqa {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(stmt,s)=(r,t) ->YaU r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yd0 x ev rec bs pl rows n bo arr tx log builder msg fence first).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YaHP x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8U x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YeR0(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUu(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
End Qm4.

Module QbJm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Lemma YiXx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yee s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt & Cache & Idx) & Order) [H P Al Span BG TG D B Old].
pose proof Rt as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Top & End & _).
unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
split;[split;[eapply YTM;eassumption|apply(YcgS s t bs pl rows n bo arr tx log builder msg fence first hp stop Rt H P(proj1 Span)Cache Idx D B);auto]|].
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Old;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End QbJm.

Module QdL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qbb Qcq Qa9 Qaq Qar Qbf QaG QaO Qad Qa4 QcV Qbm QaT Qae.
Open Scope N_scope.

Definition YhQ bs tx msg(items:list table_instance) (a:word 64):=
YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/
exists r b len,List.In r items /\YV r b len /\YA b len a.
Definition Yf5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YcS s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma Yqk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Stop Al Span BG TG Dom Byte Keep.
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


Lemma Ysq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp.
Proof.
intros(H & Al & Lim & Block & Tx & Msg & Top & End & _ & _ & _ & _ & _ & Group & _)a[B|[T|[M|(r & b & len & I & Seg & W)]]];unfold YA in *;try lia.
destruct(proj1(proj1 Group r I))as(Base & Width & Stride & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia.
Qed.
End QdL.

Module QaVX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QdL Qaq.
Lemma YbWo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)Member base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len;auto.
Qed.
Theorem YeiI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YbWo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(YbWo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(YbWo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.

Lemma YcW5 bs tx msg old fresh warm a:
YhQ bs tx msg(old++fresh)a ->YhQ bs tx msg((old++fresh)++warm)a.
Proof. intros[H|[H|[H|(r & b & len & In & Seg & Cell)]]];[left;exact H|right;left;exact H|right;right;left;exact H|right;right;right;exists r,b,len;split;[apply in_or_app;auto|auto]]. Qed.
Lemma Ygg2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros Layout Member base Off Slot R Grow Dom Byte Keep.
exact(YbWo s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm blk spec item Layout Member Off Slot R Grow Dom Byte(fun a In=>Keep a(YcW5 bs tx msg old fresh warm a In))).
Qed.
Theorem YdDc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros Layout H P Grow Cache Idx Dom Byte Keep.
exact(YeiI s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout H P Grow Cache Idx Dom Byte(fun a In=>Keep a(YcW5 bs tx msg old fresh warm a In))).
Qed.
End QaVX.

Module QQd.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaVX QaL Qaq.
Definition YUE {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
Yee s bs pl rows n bo arr tx log builder msg fence first.
Lemma YzW {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yee s bs pl rows n bo arr tx log builder msg fence first ->
exists hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm.
Proof. intro H;pose proof H as(((hp & old & fresh & warm & Rest) & _) & _);exists hp,old,fresh,warm;split;assumption. Qed.
Theorem YbsN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YUE t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(Layout & ((_ & Cache & Idx) & Order))P Al Span BG TG D B Keep.
pose proof(Yqk s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout P Al Span BG TG D B Keep)as New.
pose proof Layout as(H & _ & _ & _ & _ & _ & Top & End & _).
split;[exact New|split;[split;[exists stop,old,fresh,warm;exact New|exact(YdDc s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout H P(proj1 Span)Cache Idx D B Keep)]|]].
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Keep;[reflexivity|right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
Definition YlVf {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first hp:word 64)(old fresh warm:list table_instance):heap_assertion.
Proof.
refine {|cells:=YhQ bs tx msg((old++fresh)++warm);
holds:=fun m=>YUE(set_memory m s)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm|}.
intros m m' Keep Layout;pose proof(proj1 Layout)as(H & Al & Lim & _).
exact(YbsN(set_memory m s)(set_memory m' s)_ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout H Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl Keep).
Defined.
End QQd.

Module QdmP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Lemma Yf9P {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first:
YG ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Low High A Width((V & C & B & Stack) & G)E.
destruct(YKr a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
Qed.
End QdmP.

Module QcD4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qb8N Qeg.
Import QdmP Qm4.
Lemma Yhab {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya7(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeC s ev k v Ev);[apply(Yca s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(Ya7(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(Ya7(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya7(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(Ya0F(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yav;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yav;try discriminate;exact I).
rewrite(YblG s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=YaeD base sp i);set(pb:=YaeD base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(Ya0F(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yav;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yav;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yav;[discriminate|exact Sh]).
rewrite(YblG s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(YaYu _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(YaYu _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcM _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(YcM _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbRg base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(YbRg base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(Yf9P s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (Yjw s s6 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)WriteA)as Lu.
destruct(Ybi _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yf9P u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(Yjw z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QcD4.

Module QdmQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya7(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import Qeg QcDB.
Import Qm4 QcD4.
Lemma YheI {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(swap_call,s)=(r,t) ->YaU r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Yjw u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(Yhab en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YjRc {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "item")item ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Yqa _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Yjw x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheI x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Flow).
* pose proof(YheI x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Yqa swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End QdmQ.

Module QdmR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import Qhk Qm4 QbF2 Qgf Qaaf QbA.
Theorem Yi73 {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YOc,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & Cache & Idx) & Handles).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:YdQ s bs tx Yy)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(YcrS s u bs pl rows n bo arr tx log builder msg fence first hp Yy(proj1 Ix)Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)W))|].
pose proof G as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Top & Fin & _);unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Slots:forall j,j+8<=176 ->Y8(memory u)msg j=Y8(memory s)msg j)by(intros j Off;unfold Y8;rewrite W;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles. }
pose proof(Yqa YPi u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(YaHP z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QdmR.

Module QdmS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YaBG n)].
Import Qeg QcVq QE6.
Import QdmR Qm4.
Lemma Yi7P {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(Yqa(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Yqa(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
exact(Yi73 u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first(YP _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem Yi7V {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(Yi7P en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(YaHP u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QdmS.

Module Q9w.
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
Import Qa1O QaG QgW Qcj.
Import QdN QdO.
Import Qgf Ql3.
Lemma YfVc {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yee s bs pl rows n bo arr tx log builder msg fence first ->
Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yen ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YaPj s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(Ymd,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Q9w.

Module QUS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import Qm4 Q9w.
Theorem YbsM {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->Yd0 z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Yjw z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Yjw z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(Yjw u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YfVc entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YliZ {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YbsM s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YkK _ _ _ Path(YaY s op)eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(Yqa leaf(YaY s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(Yjw s(YaY s op)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End QUS.

Module Qcg4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.
Import Qeg Q5c QbyS QcqU Qr9.
Import QdmQ QdmS QUS Qm4.
Theorem YlrN {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YjRc en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body G)as Lu.
apply(YaHP u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem Yf9i {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
Y9n b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold Y9n,YaJl in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(YbsM s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YlrN b(YaY s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(Yjw s(YaY s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(YliZ s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(YbsM s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(Yi7V b(YaY s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first(conj A B)eq_refl M Fr(Yjw s(YaY s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Run Good).
Qed.
End Qcg4.

Module Qsr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.
Import Qeg Q5c QbyS QcqU Qr9.
Import QQl QboX.
Import Qcg4 QUS Qm4.
Definition Yav8 {F}(s:state 64 F)(op:word 8):=
Y9n(w2n op)=true \/(Yc1Z(w2w op)=true /\eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem YezR {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first:
Yav8 s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Static|(Pop & Empty)]Fetch M Fr Low Gap Live Call;[exact(Yf9i s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(YbsM s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(w2w op))in *.
pose proof(proj2(Yeqx en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(Yjw s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End Qsr.

Module QayM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import Qep Qup Qaa Qv8.
Import QVs.
Import QCy.
Import QaA.
Import QdE QbJ.
Import QA0.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qan Qc8.
Import QgO Qfs.
Import QgQ Qgo.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm Qe9.
Import Qhi Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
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
Import QaQ QaE.
Import Qoc QIh QaY Qdi Qek QY Qa1 Qca QiR Qoq QLA Qh8 QqQ Qbo.
Import Qah Qag ProtectedGlobal QdN Qeg QaG.
Import QyH Qgf Ql3.
Lemma YkT9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yee s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoH,s)=(None,t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoH,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k[<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(YMG _ _ Run).
Qed.
Theorem YiQZ {F}(mid fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped mid ->Yee mid bs pl rows n bo arr tx log builder msg fence first ->
Ya mid(strlit "done")(n2w 1) ->(forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid) ->
eval mid Yky=Some(ValWord(n2w 1)) ->evaluate(Ybv,mid)=(None,fin) ->
Yee fin bs pl rows n bo arr tx log builder msg fence first /\Ya fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If Yy9 YG5 panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya3 _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep Yky=Some(ValWord(n2w 1)))by(change(eval(Yl ep)Yky=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YXe in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(Yatr ep fin Branch)].
apply(YkT9 ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(Yl ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(Yx(Yl ep)=Yx(Yl mid));now rewrite Same|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)].
Qed.
End QayM.

Module QNK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qsr Qm4 QayM QyH Qgf Qkl.
Definition Yav6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yee s bs pl rows n bo arr tx log builder msg fence first /\exists ev rec,YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\Ya0 s ev rec.
Lemma YJR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl t=Yl s ->Yee s bs pl rows n bo arr tx log builder msg fence first ->Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Theorem Yi98 {F} root(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>Yav6 u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yee u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached root s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->~Yazf a ->L a ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached root s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
(~Yav8 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached root s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->L x -> G y /\(Yal Yap y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,Yl y=Yl x ->G x ->G y)by(exact(fun x y=>YJR x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(Ya5x root s x y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin /\(Ya fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(Yazf mid))as[(Kind & Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(w & Snap & Count)];intro ep;[exact(YbcC mid ep(proj1 Mm)Ok)|exact(Ya6g mid ep w(proj1 Mm)Snap Count)]. }
destruct(YiQZ mid fin bs pl rows n bo arr tx log builder msg fence first Mm(proj1 Lm)Done Epi Kind End)as(Gend & Stop);split;[exact Gend|now left]. }
destruct Branch as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(Ya2 x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(Yav8 a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix & ev & rec & Fr & Low & Gap & Stack).
destruct(YezR a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap(conj Stack Ix)Body)as(S & Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.

Theorem Yi9H {F}(s:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>Yav6 u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>Yee u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->~Yazf a ->L a ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
(~Yav8 a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached driver s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->L x -> G y /\(Yal Yap y=true ->L y).
Proof. exact(Yi98 driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End QNK.

Module QKc.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Definition YSJ {F}(s:state 64 F)parent:=exists base sp cap,
Yj s parent 8=Word base /\ Yj s parent 16=Word sp /\ Yj s parent 232=Word cap /\
w2n sp<=w2n cap /\ 0<w2n cap<=1024 /\ scratchStart<=w2n base /\ w2n base+32*w2n cap<=w2n parent.
Lemma Yfch {F}(s:state 64 F)parent:
Yge s parent ->YSJ s parent.
Proof. intros(base & sp & cap & fp & top & A & B & C & D & E & H & J & _);exists base,sp,cap;tauto. Qed.
Lemma Yapr {F}(s t:state 64 F)parent:
(forall i,List.In i[8;16;232] ->Yj t parent i=Yj s parent i) ->
YSJ s parent ->YSJ t parent.
Proof.
intros Keep(base & sp & cap & A & B & C & Rest);exists base,sp,cap;
rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma YOp {F}(s:state 64 F)child rec parent previous bs pl rows n bo arr tx log builder msg fence first:
Ya0 s child rec ->w2n child<=w2n parent ->YSJ s parent ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
let u:=Ye2 s parent previous in
Ya0 u parent previous /\Yee u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_ & _ & Empty & base0 & sp0 & cap0 & fp & top & _ & _ & _ & _ & _ & _ & _ & T & P & Low & Ord & High)Above
(base & sp & cap & A & B & C & Bounds & Cap & Floor & Roof)Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold YD,u,Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ybd in *;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(YQG s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.



Import Qoq Qup Qa1 Qcy Qbj QaQ Qep Qdi QiV Qaa.
End QKc.

Module QTx.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qac Qak Qcz QaC QbN Qep QM0 QIh Qok QiT Qoc Qdi Qek Qh8 QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import QeO QJ5 Qs9 Qbq Qcc QiV Qbh Qdu.
Lemma YiKL {F}(s t:state 64 F)exn:
code s=Yi ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(Ywz,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(Yh guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\Yl t=Yl u.
Proof.
intros C Err Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & sh & rv & z & Args & L & Body & _ & ->).
cbn[Ywz extra.OPT_MMAP eval]in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YahN _ _ Shape)as[err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End QTx.

Module Qcrj.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QnG Qee Qbc.
Import Qb2i Q4S QcJ QiG QuS Qa0 QaC.
Import QQ9.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
Ya s(strlit "out_size")size /\ forall len,eval s(Ykx 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len)in copied=0 \/exists base off,
eval s(Ya7(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off /\
w2n(base+off)%w+copied<=w2n rec.




Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:
code s=Yi ->Yi9 ev rec tail ->output_window s rec ->
evaluate(YrJ,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size & Size & Window)Run a High.
assert(Range:Ywl s 0(w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base & off & Base & Off & W)]];
[now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(Yag3 _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(Yao7 s t 0(w2n rec)C ltac:(lia)Range Run a(or_intror High)).
Qed.
End Qcrj.

Module Qaag.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf Qab.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 Qah QZ.





Import QbQ QbA Qcrj.


Lemma YfSX {F}(s:state 64 F)size(ev:word 64):
Ya s(strlit "out_size")size -> (size=n2w 0 \/eval s(Ykx 128)=Some(ValWord(n2w 0))) ->
Ywl s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0(w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as <-;apply N.min_0_r].
Qed.

Import QJ8 Qb1R QyE Qqk QwA Qm5 Qyl Qpp Qoj.



Import Qai.
End Qaag.

Module Q6d.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 Qah QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Lemma YlUl {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(Ykx 128)=Some(ValWord(n2w 0)) ->evaluate(Yn7,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix)Len Run.
destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(G & Keep).
destruct Fr as(FloorEv & Limit & _);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YD;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite G.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Lo by lia;lia.
Qed.
Lemma Ya6q p:p=Yy8 \/p=YtA ->
Yd9(effect_function YcE 1)(Yyo p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Q6d.

Module QBk.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Definition Ynh:prog 64:=Seq YS6 Yo2.
Definition YceL:=List.map strlit["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:
forallb(Ya2v(Ydv YceL)accounting_slots)YceL=true /\
forallb(preserves_key(strlit "ev")4)YceL=true /\
bound_frame_writes(Ydv YceL)accounting_slots Ynh=true /\YoO Ynh=true.
Proof. vm_compute;auto. Qed.
Lemma Y5v {F}(s t:state 64 F)r key:
code s=Yi ->evaluate(Ynh,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(Yao key(Ydv YceL)_(Ynh,s)C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma YKC {F}(s t:state 64 F)ev r:
code s=Yi ->YD s ev ->evaluate(Ynh,s)=(r,t) ->
forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls & Keys & Writes & Check).
assert(Sep:YeI Ynh s a)by(exact(YcJA _ _ _ _ _ _ C E(Yyb _ _ Keys)(YcJz _ _ Calls)Writes Apart)).
exact(YgH Ynh s a C Sep(Ynh,s)(reached_root _ _)Check r t Run).
Qed.
Theorem Ya39 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ynh,s)=(r,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv & Limit & _) ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(YKC s t ev r(proj1 M)Ev Run)as Keep.
pose proof(Y5v s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;apply Keys.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.

Import QyE Qpp.
Lemma YoZ {F} p q(s t:state 64 F)r:
@YCz F p ->code s=Yi ->evaluate(Seq p q,s)=(r,t) ->
(r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as <- <-;destruct Flow as[Bad|(exn & [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.



Import Qai Qaag QQ9 Qdi QiV Qab.
End QBk.

Module QdmT.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QnG Qee Qbc.
Import Qb2i Q4S QcJ QiG QuS Qa0 QaC.
Import Qay QaH QdG QG9 Qdx QfZ QxH.






Import Qoc.







Import QQ9.



Import QJ8 QyE Qm5 Qqk QwA Qdi Qfi Qzz.
Lemma YlUS {F} g p q(s:state 64 F)k m:
eval s g=Some(ValWord(n2w 0)) ->source_work YI(If g p q)s=Some k ->
source_work YI q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite Ybn in W;cbn[work_layer]in W;rewrite G in W.
change(Ylp(YI(If g p q))(work_layer YI(source_work YI)q s)=Some k)in W.
rewrite Ybn in M;rewrite M in W;now injection W.
Qed.
End QdmT.

Module QacY.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import QBk QG9 Qay QaH QdG Qa1 QdmT Qmj Qn9 Qoc Qnr.




Definition length_guard:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
Lemma paid_early_exit {F} guard p no tail(s t:state 64 F)rv k:
eval s guard=Some(ValWord(n2w 1)) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->
source_work YI(Seq(If guard p no)tail)s=Some k ->
exists j,source_work YI p s=Some j /\k=1+(1+operand_steps guard+j).
Proof.
intros T Exit W.
assert(Pick:evaluate(If guard p no,s)=(Some(panSem.Return rv),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite T;exact Exit. }
rewrite Ybn in W;cbn[work_layer]in W;rewrite Pick,T in W.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in W;cbn iota in W;rewrite <-Ybn in W.
destruct(YaQ YI p s)as(j & J);rewrite J in W;injection W as <-;exists j;auto.
Qed.
End QacY.

Module QUq.
Import alist.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Lemma YkOI {F}(s t:state 64 F)len:mapped s ->Ya s(strlit "n")len ->
evaluate(Yczl,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in *;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(Ycsu en z dst len rv M);[| |exact Call]end;
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ya8L {F}(s t:state 64 F)len rv:mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s Ya8D=Some(ValWord(n2w 0)))by(cbn[Ya8D eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If Ya8D Ybpe panLang.Skip)Ybj3,s)=(Some(panSem.Return rv),t))in E.
apply(YabB _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Ydl YaRg Ybj4 entry b rv(fun a b v Run=>Yih YaRg eq_refl a b _ Run)Body)as(u & Grow & Tail).
destruct(Ydl Yczl YdSG u b rv(YlT Yczl eq_refl)Tail)as(v & Copy & _).
apply(YkOI u v len(YP _ _ _ _ Grow M));[|exact Copy].
unfold Ya;rewrite(Ylc(strlit "n")YaRg eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem Yad9 {F}(s t:state 64 F):mapped s ->evaluate(Yn7,s)=(None,t) ->
exists len,eval s(Ykx 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & _).
change(extra.OPT_MMAP(eval s)[Ykx 120;Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ykx 120))as[v|]in Args;try discriminate Args.
destruct(eval s(Ykx 128))as[x|]eqn:N;try discriminate Args.
destruct(Yhm _ _ _ N)as(len & ->);injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(Ya8L en z len rv M eq_refl Run)end].
Qed.
End QUq.

Module QR5.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QahF QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.
Import QQd QdL Qee QaL Qar.
Definition Ycuo {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
exists hp old fresh warm dst cap,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
Yj s ev 144=Word dst /\Yj s ev 216=Word cap /\ w2n dst+w2n cap<=w2n hp /\
Yh8(YhQ bs tx msg((old++fresh)++warm)) (YnM(w2n dst)(w2n cap)).
Theorem YhBf {F}(s t:state 64 F)ev len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
eval s(Ykx 128)=Some(ValWord len) ->eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yn7,s)=(None,t) ->
Ycuo t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor & Roof & _)Ev Ix Len Cap Grow Fit Run.
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & Layout).
pose proof(proj1 Layout)as(H & Ah & Lim & _).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YacS s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Cap Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=Y7P hp len)in *.
pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YbsN s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+ unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,Y7P,Yaa;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live[_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma YQ0 {F}(s:state 64 F)ev i w:
mapped s ->YG ev ->YD s ev ->List.In i[144;216] ->Yj s ev i=Word w ->
eval s(Ya7(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(YeC s ev i w Ev);[apply(Yca s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity || lia|exact Mem]. Qed.
Theorem YkSo {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya0 s ev rec ->
Ycuo s ev bs pl rows n bo arr tx log builder msg fence first ->
eval s(Ykx 128)=Some(ValWord len) ->Yj s ev 216=Word cap ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(Yn7,s)=(None,t) ->
Ya0 t ev rec /\ Ycuo t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High)
(hp & old & fresh & warm & dst & saved & Layout & Dst & Size & Room & Disj)Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as <-.
pose proof(proj1 Layout)as(H & Al & Lim & _);pose proof Fr as(Floor & Roof & _).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaQ YI Yn7 s)as(k & W).
destruct(YczH s t ev dst cap len k(proj1 M)Ev Len
(YQ0 s ev 216 cap M Fr Ev ltac:(cbn;auto)SC)
(YQ0 s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Reuse Fit ltac:(lia)Run W)as(_ & Keys & Count & Words).
assert(Cells:forall i,List.In i[8;16;232;144;216] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?Yq in * by lia;lia. }
split.
- split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YbsN s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+ unfold Yo;rewrite Keys;exact H.
+ lia.
+ intros a Live;apply Words.
* specialize(Disj a Live);unfold YnM in Disj;lia.
* intro Eq;subst a;pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)_ Live)as Below.
rewrite Yq in Below by lia;lia.
Qed.
End QR5.

Module QbNw.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QahF QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.
Theorem YiSr {F}(s t:state 64 F)ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(Ykx 128)=Some(ValWord len) ->eval s(Ya7(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(Yn7,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Floor & Roof & Al) ((Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High) & Ix)Len Size Grow Fit Run.
pose proof Ix as(((hp & old & fresh & warm & H & AH & Lim & _) & _) & _).
change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YacS s t ev hp len cap(proj1 M)Ev H Lim Floor ltac:(lia)Len Size Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=Y7P hp len)in *.
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YD;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(YiXx s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
constructor;try assumption.
+ unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,Y7P,Yaa;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Below by lia;lia].
Qed.
End QbNw.

Module QbSf.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QahF QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.
Import QQd QdL Qee QaL Qar.
Import QUq QR5 QbNw Q6d QcJ.
Definition YeXj {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
forall len cap,eval s(Ykx 128)=Some(ValWord len) ->Yj s ev 216=Word cap ->len<>n2w 0 ->
w2n len<=w2n cap ->Ycuo s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem YkQY {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YeXj s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yn7,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first /\
(eval s(Ykx 128)<>Some(ValWord(n2w 0)) ->Ycuo t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(YlUl s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YQ0 s ev 216 cap M Fr(proj1(proj1 I))ltac:(cbn;auto)Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(YiSr s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(YhBf s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1(proj1 I)) (proj2 I)Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(YkSo s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr(proj1 I)Reuse Len Capacity NZ Within Fit Run)as(Stack & Own).
split;[split;[exact Stack|destruct Own as(hp & old & fresh & warm & dst & cap' & Layout & _);exact(proj2 Layout)]|auto].
Qed.
End QbSf.

Module QbSg.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE Qi3 QafM QcDD QXC.
Fixpoint returning_suffix(p:prog 64):prog 64:=match p with
| Seq a(panLang.Return _ as b)=>Seq a b
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q
| _=>p end.
Fixpoint returning_prefix(p:prog 64):bool:=match p with
| Seq _(panLang.Return _)=>true
| Seq a q=>falls_through a && returning_prefix q
| Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q
| _=>true end.
End QbSg.

Module QbW3.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Import QcqX QbQ QXC ProtectedGlobal QbA Qaw.
Import Parameters.
Import QbSg QbSf.


Import Qtz QeG QhH.


Lemma YlTY {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
Yj s ev 216=Word(n2w 0) ->YeXj s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as <-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia. Qed.
End QbW3.

Module QRe.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QahF QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.
Import QQd QdL Qee QaL Qar.
Import QUq QR5 QbNw Q6d QcJ.
Import Qmj QbSf QbSg QbW3 QJ QaC Qdr QT7.
Definition YxA {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
Yj s ev 216=Word(n2w 0) \/Ycuo s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma YcES {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
YeXj s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply YlTY|intros len cap N C NZ Fit;exact O]. Qed.
Lemma YfTd {F}(s t:state 64 F)ev rv:
YD s ev ->Ya s(strlit "n")(n2w 0) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Yj t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[Yh guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(Y3u s t _ Ybpe _ rv eq_refl E)as(w & Test & Path);rewrite(YcGa _ _ _ _ N Test)in Path.
change(evaluate(Ybpe,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(YcM _ _ _ _ _ _ Path)as(u & U & R);destruct(YcM _ _ _ _ _ _ R)as(v & V & Last).
destruct(YcM _ _ _ _ _ _ Last)as(z & Z & End);apply YoG in End;subst t.
destruct(Ybi _ _ _ _ U)as(_ & Gu);destruct(Ybi _ _ _ _ V)as(_ & Gv).
assert(Ev':YD v ev)by(unfold YD;rewrite Gv,Gu;exact Ev).
destruct(YbE v z _(panLang.Const(n2w 0))_(n2w 0)(Ydy _ _ ev 216 Ev')eq_refl Z)as(_ & Cell & _);exact Cell.
Qed.
Lemma Yhs1 {F}(s t:state 64 F)ev:
code s=Yi ->YD s ev ->eval s(Ykx 128)=Some(ValWord(n2w 0)) ->
evaluate(Yn7,s)=(None,t) ->Yj t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Ykx 120;Ykx 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(Ykx 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(YfTd en z ev rv Ev eq_refl Run)end.
Qed.
Theorem Yatn {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first /\YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(YkQY s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(YcES _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)E)as(It & Own).
split;[exact It|destruct(classic(eval s(Ykx 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(Yhs1 _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End QRe.

Module QIK.
Import Base Classical.
Import words.
Import panSem.
Import QaL QbA.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=>
(exists i,List.In i[32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i[48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;
holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(Y8 m rec 48)<=w2n parent /\
(Y8 m rec 80=n2w 0 \/w2n(Y8 m rec 72)+w2n(Y8 m rec 80)<=w2n(Y8 m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i[32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i[48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold Y8 in *;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End QIK.

Module Qvk.
Import Base Classical.
Import words.
Import panSem.
Import QaL QAB Qma Qel QZ Qap QRe.
Open Scope N_scope.
Import QIK.
Definition suspended_output_cells:=QIK.suspended_output_cells.
Definition suspended_output:=QIK.suspended_output.
Lemma YheC {F}(s:state 64 F)parent rec bs pl rows n bo arr tx log builder msg fence first:
holds(suspended_output parent rec)(memory s) ->YxA s parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Zero _];left;exact Zero. Qed.
Lemma Ylri child parent rec:
YG parent ->YG child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
forall addr,cells(suspended_output parent rec)addr ->Yen child rec addr.
Proof.
intros(_ & End & _) (_ & Endc & _)Gap Above addr[(i & In & ->)|(i & In & ->)].
- change(w2n parent+280<=2965299200)in End;assert(Small:i<280)by(destruct In as[<-|[<-|[]]];lia).
assert(High:w2n child+280<=w2n(parent+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[intros j J;apply Yab3;[exact High|repeat destruct J as[<-|J];try contradiction;lia]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq rec 32)in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(YfsQ child rec rec i Gap).
+ change(w2n child+280<=2965299200)in Endc;change(dimword 64)with 18446744073709551616;lia.
+ now left.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
Qed.
Theorem Ylrs {F}(s t:state 64 F)child parent rec:
YG parent ->YG child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall addr,Yen child rec addr ->memory t addr=memory s addr) ->
holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
intros P C Gap Above Keep;apply holds_local;intros a Own;apply Keep;exact(Ylri child parent rec P C Gap Above a Own).
Qed.
End Qvk.

Module Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QdX Qvk QoL.
Definition YtW {F}(s:state 64 F) (child rec:word 64):=
exists base cap top,Yj s child 8=panSem.Word base /\Yj s child 232=panSem.Word cap /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\w2n top<=w2n rec /\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Lemma Yal6 {F}(x y:state 64 F)child rec:
Yx y=Yx x ->YtW x child rec ->YtW y child rec.
Proof. intros Eq(base & cap & top & B & C & T & G);exists base,cap,top;unfold Yj in *;rewrite(f_equal fst Eq:memory y=memory x),(f_equal snd Eq:globals y=globals x);auto. Qed.
Theorem YeMD {F}(s t:state 64 F)parent kind msg fp sp len ret:
mapped s ->Ybd s ->YD s parent ->YpE s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YtW t child rec.
Proof.
intros M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run.
destruct(YajI s t parent kind msg fp sp len ret M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run)
as(child & rec & base & -> & Active & Rc & (f & top & Fptr & T & Order & Bound) & Below & Bank & End & Ptr & Height & Cap).
exists child,rec;split;[reflexivity|split;[exact Rc|exists base,(n2w 32),top;auto 7]].
Qed.
Lemma YczK {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\Yj t ev 8=panSem.Word base /\Yj t ev 232=panSem.Word cap.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(Ye2M y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YcwO y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(Ycgt y v sp _(proj1 K)ltac:(lia)Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in *;rewrite Mem,Globals,Gl;auto.
Qed.
End Qpf.

Module QM3.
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
Import Qpf.
Theorem Ycpy input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Ya0 s child rec /\YtW s child rec.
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
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
destruct(YeMD op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybo op msg 120)Len Run)
as(c' & r' & Ret2 & Cur2 & Bank);rewrite Ret in Ret2;injection Ret2 as <-;rewrite C in Cur2;injection Cur2 as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(Yal6 z s c rec);[exact(f_equal(@Yx _)End)|exact Bank]].
change(Ya0(Yl s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(Ybd z);unfold Ybd in *;rewrite <-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.

Theorem YbsX input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Ya0 s child rec.
Proof.
intros D start U P At Time;destruct(Ycpy input ctxt s0 k lower s D U P At Time)
as(ev & rec & Fr & Lo & Gap & Stack & Bank);exists ev,rec;auto.
Qed.
End QM3.

Module Qcg5.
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
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.

Import Qapb.
Import Qcrg Qcrh QyH Qgf.
Import QaXK Qb82.
Import QbW2.
Import Qcri Qbh QkO QM3.
Theorem Yhfi input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
exists raised finish,YAL raised s finish t(ValWord child) /\(if raised then Ybh s child 64<3000 else
(forall operand,Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->
Yj finish child 112=Word msg /\Yj finish msg 136=Word(n2w 0) /\(Yj finish msg 168=Word(n2w 1) \/(Yj finish msg 104=Word operand /\memory finish operand=memory s operand))) /\(forall rec,Ypc s child rec ->Ypc finish child rec) /\exists fee,(fee=0 \/fee=100 \/fee=3000) /\Ybh finish child 64+fee=Ybh s child 64 /\Yj finish child 192=Yj s child 192).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YeCK s t(ValWord child)(proj1 M)Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s;split;[exact Skip|split].
{ intros operand _ Code;destruct Inputs as(ptr & _ & _ & _ & _ & _ & Flag & _);exact(conj Link(conj Flag(or_intror(conj Code eq_refl)))). }
split;[auto|];exists 0;split;[now left|split;[lia|reflexivity]]. }
exists raised,finish;split;[exact Exit|].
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
assert(Orders:forall j,List.In j[64;192] ->Yf0 dispatch(child+n2w j)%w).
{ intros j J;apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct J as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yhfo input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(Out:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
destruct raised.
{ change(Ybh dispatch child 64<3000)in Result;unfold Ybh,Yj in *;now rewrite <-In. }
destruct Result as(fee & C & Paid & Spill).
split.
{ intros operand Target Code.
assert(O:Yf0 dispatch(child+n2w 112)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Gas:Yj dispatch msg 104=Word operand)by(unfold Yj;rewrite In;exact Code).
destruct(Yd0W input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk & Fg & Addr).
pose proof(Yd0V input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval Target Gas)as Val.
destruct InputsE as(ptr & _ & _ & _ & _ & _ & Fl & _).
unfold Yj in *;rewrite Out;split;[exact Lk|split;[now rewrite Fg|]].
destruct Addr as[Dis|A];[now left|];destruct Val as[Dis|V];[now left|right;rewrite A,Gas,V,In;auto]. }
split.
{ intros rec(Es & Cr & Tag).
assert(Pr:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root Prep).
destruct(YbsX input ctxt s0 k lower s D U' P' Pr ltac:(lia))as(ch & rc & _ & Low & Gap & Stack).
destruct Stack as(Ec & Cc & _);unfold YD in *;rewrite Es in Ec;injection Ec as <-;rewrite Cr in Cc;injection Cc as <-.
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;rewrite Yq by(pose proof(w2n_lt child);lia);reflexivity).
assert(O:Yf0 dispatch y)by(exact(YbKO start s depth dispatch lower child rec y M0(Yad _ _ _ D)U' P' Pr ltac:(lia)Layout Visit Eq At Cr ltac:(lia))).
pose proof(YfcH input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
split;[rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Es|split].
- rewrite(YbD _ _(@Yms _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun),Gl;exact Cr.
- unfold Yj;change(memory finish y=Word(n2w 0));rewrite Out,Held,In;exact Tag. }
exists fee;split;[exact C|split];unfold Ybh,Yj in *;now rewrite Out,<-In.
Qed.
End Qcg5.

Module QbhK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qak QY Qbh QkO Qlg.
Open Scope N_scope.
Lemma YdXx {F}(s:state 64 F)child rec:
Ypc s child rec ->Yys 1 s=Some(Ybh s child 64+Ybh s child 192+1+YgO s child rec).
Proof.
intros(E & C & K);assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
unfold Yys,YaS2;rewrite E,C;cbn[ValWord];rewrite(Yc3W _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];rewrite YcYd;cbn[Ygp List.fold_right];unfold YG7;cbn;now rewrite N.add_0_r.
Qed.
Lemma YlcC {F}(s t:state 64 F)child rec initial fee:
Ypc t child rec ->Yj s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->
Yj s child 192=panSem.Word(n2w 0) ->Ybh t child 64+fee=Ybh s child 64 ->
Yj t child 192=Yj s child 192 ->
exists value,Yys 1 t=Some value /\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;
pose proof(YdXx t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold Ybh in *;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold YgO;destruct(_ && _)%bool;lia.
Qed.
End QbhK.

Module Qcrk.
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
Import Qb80 QcgX QkO Qlg.
Import QLG QU5 Qcg5 QgS Qbh QbhK QFx.
Definition YgF4 {F}(sys last:state 64 F)frame msg:=
exists post target,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) /\
Ya sys(strlit "target")target /\w2n target<scratchStart /\w2n msg+176<=scratchStart /\Yj post frame 112=Word msg /\Yj post msg 136=Word(n2w 0) /\
(Yj post msg 168=Word(n2w 1) \/(Yj post msg 104=Word target /\memory post target=memory sys target)).
Theorem Ye14 input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists after last frame msg rec gas,
reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yj after frame 112=Word msg /\Ypc after frame rec /\YeuF after frame /\Yj after frame 64=Word(n2w 30000000) /\
Yj after frame 192=Word(n2w 0) /\Yys 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,YAL false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\Ypc finish frame rec /\Yys 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->
Ypc post frame rec /\spendable post frame+fee=30000000) /\YgF4 sys last frame msg.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YkRB input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder & target & Paid & Target & Operand & Code & Low & High & Site & Body & Name & Empty & Order & G & (fence & first & Warm) & Inputs & I & Out & Frame & _).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaN _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(YdgD input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(Yn _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))
as(after & last & Tail & Exec & Ch & Layout & Packet & Link & Env & Active & h & Prefix & Handle).
assert(Room:w2n msg+176<=w2n h)by(exact(YNe en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
pose proof(YBJ en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as Wa.
pose proof(YYP en after msg bs h h Inputs Prefix Room)as ArgsA.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
assert(PaidA:Yj after msg 40=Word(n2w 30000000)).
{ unfold Yj;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
pose proof(Yn _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YaN _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(YeAR input ctxt s0 k after frame lower D Un Pn(Yn _ _ _ _ _ _ At Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(Yj after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
exists after,last,frame,msg,rec,value;split;[exact Prep|split;[exact Exec|split;[exact Link|split;[exact Root|split;[apply(proj1 Iff);vm_compute;discriminate|]]]]].
split;[exact Left|split;[exact Spill|split;[exact Pot|split;[exact Rate|]]]].
destruct(Yhfi input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut)Layout Link Env ArgsA Wa(proj1 Order)(proj2 Order)(Handle fence first Warm)Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(Ybh after frame 64<3000)in Normal;unfold Ybh in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
destruct(YlcC after finish frame rec 30000000 fee Rt Left ltac:(change(30000000<18446744073709551616);lia)Spill Pay S)as(v & Pval & Total).
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold Ybh in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
exists finish,fee,v;split;[exact Exit|split;[exact F|split;[exact Rt|split;[exact Pval|split;[exact Total|split;[exact Balance|]]]]]].
destruct Exit as(u & Path & Same & Up).
split.
{ intros post Visit;
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(u=post)by(exact(Yaif sys u post(YN _ _(proj1 M)_ _ At) (Yn _ _ _ _ _ _ Child Path)Visit));subst u.
split;[exact(YaK1 finish post frame rec Same Rt)|].
unfold spendable,Ybh,Yj;rewrite(f_equal fst Same:memory post=memory finish);exact Balance. }
destruct(Startup target Target ltac:(unfold Yj;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]))as(Lm & Flg & Miss).
assert(Heap:w2n bs<=w2n h). { pose proof G as(h0 & old & fresh & Ptr & _ & _ & Fit & FitTx & _);unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;lia. }
exists u,target;split;[exact(Yn _ _ _ _ _ _ Child Path)|split;[exact Up|split;[exact Target|split;[pose proof Warm as(hh & _o & _f & _w & Hw & _ & Bound & _);unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;change(w2n h<=scratchStart)in Bound;lia|split;[exact(proj1 Empty)|]]]]].
assert(Mu:memory u=memory finish)by exact(f_equal fst Same).
unfold Yj in *;rewrite Mu;split;[exact Lm|split;[exact Flg|]].
destruct Miss as[Dis|(Addr & Word)];[now left|right;split;[exact Addr|rewrite Word,Keep;[exact Operand|lia]]].
Qed.
End Qcrk.

Module QdmU.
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
Import Qa6.
Import Qkj.
Import Q7E Q9k.
Import Qcrk Qb80 QcgX QkO Qlg QFx QgS.
Theorem YiMi input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first after last frame msg rec gas,
reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\
(first=sys \/Y0G Yk9 b YqL first sys) /\Yl first=Yl b /\(exists fin ret,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin) /\
reached(Yh guestFn_process_unchecked_system_transaction)first preparation after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yj after frame 112=Word msg /\Ypc after frame rec /\YeuF after frame /\Yj after frame 64=Word(n2w 30000000) /\
Yj after frame 192=Word(n2w 0) /\Yys 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,YAL false after finish last(ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\Ypc finish frame rec /\Yys 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached(Yh guestFn_process_unchecked_system_transaction)first prepared post ->
Ypc post frame rec /\spendable post frame+fee=30000000) /\YgF4 first last frame msg.
Proof.
intros D start Root R Cut U P.
pose proof(evaluate_clock _ _ _ _ R)as Time.
destruct(Ygar input ctxt s0 k sys lower D Root ltac:(lia)U P)
as(b & first & bo & arr & pl & rows & n & bs & At & First & Frame & Phase & Journal & Input & KeyLo & Group).
assert(Returned:exists fin ret,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin).
{ destruct Phase as[->|(ret & fin & tail & Run & _ & Eq & _ & Site)];[exists end_,rv;auto|].
exists fin,ret;split;[exact Run|pose proof(YaH _ _ _ _ Site);lia]. }
destruct Returned as(fin & ret & Run & Past).
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(Ye14 input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P Past Run ltac:(lia)B Group Floor KeyLo)
as(after & last & frame & msg & rec & gas & Fields).
exists b,first,after,last,frame,msg,rec,gas;split;[exact At|split;[exact First|split;[exact Phase|split;[exact Frame|split;[exists fin,ret;auto|exact Fields]]]]].
Qed.
End QdmU.

Module Qcrl.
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
Import QkO QZo QLG.
Import Qb1 QAf Qai QdC.
Import QhH QeG QbhK QhL Qci Qcl QaM QaB Qap QZ Qbq Qbh QgS Qlg.
Theorem Yke7 {F}(post launch en mid head:state 64 F)ev rec ret fee budget:
mapped post ->Ybd launch ->mapped launch ->YG ev ->w2n rec+104<=w2n ev ->Ypc post ev rec ->
spendable post ev+fee=budget ->caller_path(Ylj "frame_start")Ycq launch prepared post ->
YjC launch ev ->Yl en=Yl launch ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
Yl head=Yl mid -> Ypc head ev rec /\spendable head ev+fee<=budget /\
exists n,Yys 1 head=Some n /\n+fee<=budget+2.
Proof.
intros M Empty Ml Fr Gap Root Balance Path Q Entry Run Finish.
destruct Root as(Ev & Cur & Tag);destruct(YfW _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(YSD _ _ _(proj1 M)Cur Prefix)as(Gl & Keep).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Le:Yx launch=Yx z)by exact(eq_sym Data).
assert(G:globals launch=globals post)by(exact(eq_trans(f_equal snd Le)Gl)).
assert(Mem:forall a,a<>(rec+n2w 24)%w ->memory launch a=memory post a)by(intros a H;rewrite(f_equal fst Le:memory launch=memory z);exact(Keep a H)).
assert(RootL:Ypc launch ev rec).
{ unfold Ypc;rewrite G;split;[exact Ev|split;[exact Cur|unfold Yj;rewrite Mem;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]]]. }
assert(Cap:spendable launch ev=spendable post ev).
{ unfold spendable,Ybh,Yj;rewrite !Mem;try reflexivity;intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Initial:QrV.root_credit launch ev rec(budget-fee)).
{ destruct RootL as(E & C & T);split;[exact(conj E(conj C(spill_root launch ev rec T)))|lia]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ml).
assert(Em:Ybd en)by(change(Ybd(Yl en));rewrite Entry;exact Empty).
assert(Geo:Yi9 ev rec[])by(split;[exact Fr|split;[exact Gap|intros f H;inversion H]]).
assert(Credit:QrV.root_credit mid ev rec(budget-fee)).
{ refine(YiQs en mid ev rec ret _ Me Em Geo _ Run).
intros x z0 r Frame Done Body.
apply(YF2 launch z0 ev rec _);[|exact Initial].
apply(YadW launch x z0 ev r Ml(proj1 RootL)Q(eq_trans Frame Entry));[intros ->;exact Done|exact Body]. }
destruct(YF2 mid head ev rec _(f_equal(@Yx F)Finish)Credit)as((Eh & Ch & Chain) & Bound).
inversion Chain;subst;try match goal with H:spill_chain _ _ _[] |- _=>inversion H end.
assert(Single:Ypc head ev rec)by(repeat split;assumption).
split;[exact Single|split;[lia|]].
rewrite(YdXx head ev rec Single);eexists;split;[reflexivity|].
unfold spendable in *;unfold YgO;destruct(_ && _)%bool;lia.
Qed.

Theorem YdNc {F}(post launch en mid head:state 64 F)ev rec ret fee:
mapped post ->Ybd launch ->mapped launch ->YG ev ->w2n rec+104<=w2n ev ->Ypc post ev rec ->
spendable post ev+fee=30000000 ->caller_path(Ylj "frame_start")Ycq launch prepared post ->
YjC launch ev ->Yl en=Yl launch ->evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
Yl head=Yl mid -> Ypc head ev rec /\spendable head ev+fee<=30000000 /\
exists n,Yys 1 head=Some n /\n+fee<=30000002.
Proof. exact(Yke7 post launch en mid head ev rec ret fee 30000000). Qed.
End Qcrl.

Module QdmV.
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
Import QkO QZo QLG.
Import Qb1 QAf Qai QdC.
Import QhH QeG QbhK QhL Qci Qcl QaM QaB Qap QZ Qbq Qbh QgS Qlg.
Import Q9k.
Import Parameters.
Lemma YlfD {F}(post launch:state 64 F)child rec msg target:
code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(Ylj "frame_start")Ycq launch prepared post ->
Yj post child 112=panSem.Word msg ->Yj post msg 136=panSem.Word(n2w 0) ->
(Yj post msg 168=panSem.Word(n2w 1) \/Yj post msg 104=panSem.Word target) ->
(memory launch target=memory post target ->YPk launch target) ->YjC launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices Test.
destruct(YfW _ _ _ _ _ Path)as(z & Prefix & Data);destruct(YSD _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yj launch child 112=panSem.Word msg).
{ unfold Yj;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|Code].
- destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End QdmV.

Module QZd.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Lemma YfgD {F} outside mark p(sys s t:state 64 F):
forallb(YaE mark outside)(functions guestAst)=true ->
forallb(YaE(fun q=>negb(separated mark outside q))(outside_names YFD))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside q))(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YFD)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YaBa mark outside Closed root sys p s
(YUO mark outside Closed root sys p s C Safe A Live)Hit C p t
(YUO mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One(panLang.Const _) (Seq(While _(Dec d One _(Seq(If _ _ _)_)))_) => bool_decide(k=strlit "go") && bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YFD).
Example driver_unique_tables:
forallb(YaE driver_mark outside_driver)(functions guestAst)=true /\
forallb(YaE(fun q=>negb(separated driver_mark outside_driver q))(outside_names YFD))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YFD)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YVj {F}(sys s t:state 64 F):
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_run_frames)s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_run_frames)t ->s=t.
Proof. destruct driver_unique_tables as(A & B & C);exact(YfgD outside_driver driver_mark(Yh guestFn_run_frames)sys s t A B C eq_refl). Qed.
End QZd.

Module QaXL.
Import QCy QaE QbF QeG.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.
Import Qa6.
Import Qkj.
Import Q9k.
Import Qcrk Qb80 QcgX QFx.
Import QdmU Qcrl QdmV QjD Qcl Qci QhL Qbs QbK Q2l Q7E QgS Qlg Qq1 QkO Qap Qbu.
Theorem YiMf input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first head done_ ret frame rec fee n,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\(first=sys \/clock sys<clock first) /\reached(Yh guestFn_process_unchecked_system_transaction)first driver head /\
evaluate(driver,head)=(Some(panSem.Return ret),done_) /\Ypc head frame rec /\(fee=0 \/fee=100 \/fee=3000) /\
spendable head frame+fee<=30000000 /\Yys 1 head=Some n /\n+fee<=30000002 /\Yf2s head.
Proof.
intros D start Sys Run Cut U P.
destruct(YiMi input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & after & last & frame & msg & rec & gas & At & First & Phase & Frame & (fin & rv0 & Exec & Time) & Prep & Child & _ & _ & _ & _ & _ & _ & _ &
finish & fee & value & _ & Fee & _ & _ & _ & _ & Paid & post & target & Post & Up & Target & Ptr & MsgFit & Link & Flag & Choice).
pose proof(Yn _ _ _ _ _ _ At First)as System;pose proof(Yn _ _ _ _ _ _ System Post)as Rp.
destruct(Paid post Post)as(Root & Balance).
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Up)as(launch & launch_exit & Path & Go & _ & End).
pose proof(Yn _ _ _ _ _ _ Rp Go)as Ru.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Ru)as Ms.
destruct(YfW _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(YSD _ _ _(proj1 Mp)(proj1(proj2 Root))Prefix)as(G & _).
assert(Gl:globals launch=globals post)by(exact(eq_trans(eq_sym(f_equal snd Data))G)).
assert(Ev:YD launch frame)by(unfold YD;rewrite Gl;exact(proj1 Root)).
assert(Cur:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gl;exact(proj1(proj2 Root))).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args q ls sh Pair R Here Enter T Aren;exact(U p a f args q ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R T;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Post Go))as Tu;rewrite Exec,End in Tu;cbn[snd]in Tu.
destruct(YUF input ctxt s0 k lower launch frame D U' P' Ru ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Ev)as(rc & Fr & Cr & Low & Gap).
rewrite Cur in Cr;injection Cr as <-.
assert(Room:w2n frame+280<=dimword 64)by(pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Q:YjC launch frame).
{ destruct Choice as[Disabled|(Address & Kept)].
- destruct(YfW _ _ _ _ _ Path)as(u & Step & EndU);destruct(YSD _ _ _(proj1 Mp)(proj1(proj2 Root))Step)as(_ & Keep).
assert(L:forall i,i<=168 ->Yj launch msg i=Yj post msg i).
{ intros i I;unfold Yj;rewrite <- (f_equal fst EndU:memory u=memory launch);apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(Cell:Yj launch frame 112=Word msg).
{ unfold Yj;rewrite <- (f_equal fst EndU:memory u=memory launch),Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia]. }
destruct(Yj launch msg 104)as[w]eqn:A;exists msg,w;split;[exact Cell|split;[rewrite L by lia;exact Flag|split;[exact A|right;right;rewrite L by lia;exact Disabled]]].
- apply(YlfD post launch frame rec msg target(proj1 Mp)(proj1(proj2 Root))Low Gap Room MsgFit Ptr Path Link Flag(or_intror Address)).
intros Same;apply(Ydvz input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia)U P Ycq launch Ru);now rewrite Same,Kept. }
destruct(YaB start_call YDi launch launch_exit _ eq_refl End)as(next & Call & Tail).
destruct(YcW launch next None _ _ Call)as(p & ls & sh & startup_ret & mid & Ent & Body & FrameEnd & _).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock launch))in *.
assert(Ren:reached Ycq launch(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycq launch YDi next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaB drive(panLang.Return(Var Local(strlit "child")))next launch_exit _ eq_refl Tail)as(back & Drive & Ret).
destruct(YcW next back None _ _ Drive)as(q & ds & rt & out & driver_end & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached Ycq launch driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(YeD input ctxt s0 k _ _ launch(strlit "evm_empty")D Ru ltac:(cbn;auto))as Empty.
destruct(YdNc post launch en mid head frame rec _ fee Mp Empty Ms Fr Gap Root Balance Path Q eq_refl Body FrameEnd)as(Rh & Budget & n & Pot & Max).
assert(Order:first=sys \/clock sys<clock first).
{ destruct Phase as[Eq|(r0 & f0 & t0 & Run0 & _ & T0 & _ & Later)];[now left|right].
pose proof(YaH _ _ _ _ Later)as C0.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Rhead))as C1.
change(evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return r0),f0))in Run0;rewrite Run0,Dr in C1;cbn[snd]in C1.
pose proof(evaluate_clock _ _ _ _ Dr)as C2.
pose proof(YaH _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Step))as C3.
destruct Enter as(_ & _ & _ & Nz);
assert(Ch:clock head=clock next-1)by reflexivity;lia. }
exists b,first,head,driver_end,out,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Post Go)Rhead)|split;[exact Dr|split;[exact Rh|split;[exact Fee|split;[exact Budget|split;[exact Pot|split;[exact Max|]]]]]]]]]].
destruct Rh as(Eh & Ch & Kind);exists frame,rec;split;[exact Eh|split;[exact Ch|split;[exact Kind|unfold spendable in Budget;lia]]].
Qed.

Import QZd.
Theorem YfYN input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first frame rec fee n,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\ (first=sys \/clock sys<clock first) /\ (fee=0 \/fee=100 \/fee=3000) /\
(exists head,reached(Yh guestFn_process_unchecked_system_transaction)first driver head) /\
forall h,reached(Yh guestFn_process_unchecked_system_transaction)first driver h ->
Ypc h frame rec /\ spendable h frame+fee<=30000000 /\Yys 1 h=Some n /\n+fee<=30000002 /\Yf2s h.
Proof.
intros D start Sys Run Cut U P.
destruct(YiMf input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & head & done_ & ret & frame & rec & fee & n & At & First & Order & Head & Dr & Root & Fee & Paid & Pot & Max & Fund).
exists b,first,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact Fee|split;[now exists head|]]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At First))as Mf.
intros h H;rewrite(YVj first h head(proj1 Mf)H Head);exact(conj Root(conj Paid(conj Pot(conj Max Fund)))).
Qed.
End QaXL.

Module Q4C.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.
Import QbK.
Import QaA1.
Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.


Import Qji.
Import QaXL QJ Qai QbG Qlg QcY Qaa QaQ.
Definition YfY8 {F}(start:state 64 F)lower(h:state 64 F):=exists sys last ret,
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys /\
(forall other,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)other ->clock other<=clock sys) /\
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),last) /\lower<=clock last /\
reached(Yh guestFn_process_unchecked_system_transaction)sys driver h.
End Q4C.

Module QcV0.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import QpD QbU Qik Qdl QG Qaf QJ QN QT QQ Qa0 Qav Qam Qae Qc0.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YgWC {F}(s t:state 64 F)de se ne dst n:
mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->
w2n dst+w2n n<=w2n Yy ->
evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->
globals t=globals s /\
forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & last & Args & Lookup & Copy & _ & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(YkY _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(YzT(strlit "memcpy")eq_refl args body ls sh CodeLookup en last _(proj1 Map)Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:YaaK s[de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as <- _ <-|discriminate A].
assert(w2n Yy+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(YaPp s _ body ls sh a(proj1 Map)Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(Ylvl body en a 1(proj1 Map)SeparatedRanges _ _ _ _ _ Check CodeLookup
en last _(reached_root _ _)Copy).
Qed.
End QcV0.

Module QaxQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QcV0 QbL QaB Qac QaM QJ Qaf QN QT QU QQ Qa0 Qad Qae Qat.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import alignment.
Import Ast.
Import QaoI Qd0 QfZ QZ Qao.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64)count:Prop:=
forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem YgXo {F}(s t:state 64 F)key de se tail hp src count ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
(forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->
evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
let next:=Yaa hp(n2w(8*count))in
exists u last,mapped u /\Yo u next /\w2n hp+8*count<=w2n next<=w2n Yy /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(YdK(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(Yo s p)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(YaB(discard "memcpy"[Var Local key;se;de])tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(YgWC before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(Yaa hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as <-.
assert(Sz:w2n(@n2w 64(8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n Yy)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain & _ & Endian & _).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(YeM1 before u(Var Local key)se de src hp count(proj1 Mb)Destination Src Length Cap As Al Before
ltac:(pose proof(w2n_lt next);lia)Copy)as Image.
exists u,done_;split;[exact(YP _ _ _ _ Copy Mb)|split].
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(Yhv _ _ _ _ Copy);reflexivity|split]]].
+ intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+ split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !YagQ,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End QaxQ.

Module QwO.
Import Base.
Import words.
Import panSem.
Import Qar QY Qad Qmy Qaq Qa4 QaL QaG QZ Qae.
Import Ast.
Import mlstring.
Import string.
Import QN QT Qbb Qad QaG QU QQ QG.
Open Scope N_scope.
Definition YaKM(hp:word 64)r(word_address:word 64):=
let a:=table_arrays_at r in
exists base bytes,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp /\
Ynz base bytes(Yv r)(array_keys a)(array_nodes a)(array_order a)
(YcT a)(Qar.table_stride r) /\YA base bytes word_address.
Lemma YF4 {F}(en z:state 64 F)hp r key value ret w:
Ybb en hp r ->Yo en hp ->w2n hp<=w2n Yy ->mapped en ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
YaKM hp r w ->memory z w=memory en w.
Proof.
intros Ready H Limit E T K V Run(base & bytes & Low & Size & Top & Apart & Own).
exact(YjU en z hp r key value ret Ready H Limit E T K V Run base bytes w Low Size Top Apart Own).
Qed.
Lemma YeOp hp r owns base bytes off:
Yat owns r ->owns base bytes ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(hp:word 64) ->
off+8<=bytes ->YaKM hp r(base+n2w off)%w.
Proof.
intros Apart O Low Size Top Slot;exists base,bytes;split;[exact Low|split;[exact Size|split;[exact Top|split]]].
- exact(proj1(YeZ owns r)Apart _ _ O).
- pose proof(w2n_lt hp);unfold YA;rewrite Yq by lia;lia.
Qed.
End QwO.

Module Qbo6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import QbCv Qoi Qcd Qk2 QwO Qaq Qa4 QaG Qar QaS QhU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ya2H {F}(s:state 64 F)hp next row:
YaM s hp row ->w2n hp<=w2n next ->YaM s next row.
Proof.
intros((B & Width & Wide & Contents) & Links)Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(Ylh s s hp next _ _ _(table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YjJT {F}(t:state 64 F)hp stop row nodes ord w:
Ybb t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
YaKM hp row w ->YaKM stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow(base & bytes & Low & Sz & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold Ynz;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold YS;repeat split;left;lia.
Qed.
End Qbo6.

Module QcD5.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yefi:=match Yh guestFn_htab_copy with
|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _ q)))=>q|_=>Skip end.

Theorem YgVL {F}(s t:state 64 F)tab hp cap stride ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->
Ya s(strlit "t")tab ->Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->
evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let next:=Yaa hp(n2w 88)in
exists u last,mapped u /\Yo u next /\w2n hp+88<=w2n next<=w2n Yy /\
Ya u(strlit "t")tab /\Ya u(strlit "n")hp /\
Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11 /\
evaluate(Yefi,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H Lim Al At Older T[Dc C] [Ds S]Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Rest & ->).
change(eval s(Qgn.YeB 80)=Some v)in Read.
rewrite(Ydn s tab 80 _ T Dc C)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & prior & Read & Body & ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in *.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change(eval pre(Qgn.YeB 8)=Some v)in Read.
rewrite(Ydn pre tab 8 _ Tp Ds S)in Read;injection Read as <-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in *.
assert(Te:Ya en(strlit "t")tab)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(YgXo en prior(strlit "n")(Const(n2w 88))(Var Local(strlit "t"))
Yefi hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity)eq_refl
ltac:(intros;reflexivity)
ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te)Body)
as(u & last & Mu & Hu & Fit & Gu & Lu & Old & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:Ya u(strlit "t")tab /\Ya u(strlit "n")hp /\
Ya u(strlit "nodecap")(n2w cap) /\Ya u(strlit "stride")(n2w stride)).
{ unfold Ya;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu & Nu & Cu & Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End QcD5.

Module QdmW.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Qa0 Qgn Qak QaF QaJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YfG4 key off size tail:prog 64:=
DecCall key One(strlit "alloc")[size]
(Seq(discard "memcpy"[Var Local key;YeB off;size])
(Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).

Theorem YkNI {F}(s t:state 64 F)key off size tail hp tab hdr src count ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->
key<>strlit "t" ->key<>strlit "n" ->Ya s(strlit "t")tab ->Ya s(strlit "n")hdr ->
Yaj s tab off src ->eval s size=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->
evaluate(YfG4 key off size tail,s)=(Some(panSem.Return ret),t) ->
let next:=Yaa hp(n2w(8*count))in
exists u last,mapped u /\Yo u next /\w2n hp+8*count<=w2n next<=w2n Yy /\
locals u=(locals s |+ (key,ValWord hp)) /\memaddrs u=memaddrs s /\
Yaj u hdr off hp /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\
copied_words s u src hp count /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H L Al As Older Size Fit K J T N[Dom Cell]Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))(YeB off)=Some(ValWord src)).
{ intros z Mem D B;apply(Ydn _ tab).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z(tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z(tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(YgXo s t key size(YeB off)_ hp src count ret M H L Al As Older Size Len Same Read Run)
as(x & last & Mx & Hx & Ext & Gx & Lx & Old & Image & Body & End).
destruct(YaB(Store(increment(strlit "n")(n2w off))(Var Local key))tail x last ret eq_refl Body)
as(u & StoreRun & Rest).
assert(Nx:Ya x(strlit "n")hdr).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:Ya x key hp).
{ unfold Ya;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(YbE x u _(Var Local key)_ hp(Ybc _ _ _ _ Nx)Kx StoreRun)as(D & W & Frame).
destruct(Ybi _ _ _ _ StoreRun)as(Lu & Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(Yl t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(YP _ _ _ _ StoreRun Mx)|split;[unfold Yo;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;
rewrite !Yq in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End QdmW.

Module Qb83.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import extra.
Import QcD5 QdmW QkN Qfi QaJ QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Inductive component := key_array | node_array | order_array.
Definition YdnZ c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition YaNb c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition YcLX lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition Yeja c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8)end.
Definition Ybpw cap lanes c:=(cap+1)*YcLX lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with[]=>panLang.Return(Var Local(strlit "n"))
|c::rest=>YfG4(YdnZ c)(YaNb c)(YaBq(strlit "nodecap")(Yeja c))(copy_schedule rest)end.
Lemma YhSv:Yefi=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F)tab hdr cap lanes:=
Ya s(strlit "t")tab /\Ya s(strlit "n")hdr /\Ya s(strlit "nodecap")(n2w cap) /\Ya s(strlit "stride")(n2w(8*lanes)).
Definition YbWv {F}(s:state 64 F)(tab hp:word 64)cap lanes c src:=
Yaj s tab(YaNb c)src /\aligned 3 src /\w2n src+8*Ybpw cap lanes c<=w2n hp.
Definition Yh7S {F}(s u:state 64 F)hdr hp cap lanes c src:=
let off:=YaNb c in let count:=Ybpw cap lanes c in
Yaj u hdr off hp /\copied_words s u src hp count /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem Yk3d {F}(s t:state 64 F)tab hdr hp cap lanes c cs src ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n hdr+88<=w2n hp ->
copy_bindings s tab hdr cap lanes ->YbWv s tab hp cap lanes c src ->
evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->
let count:=Ybpw cap lanes c in let next:=Yaa hp(n2w(8*count))in
exists u last,mapped u /\Yo u next /\aligned 3 next /\w2n hp+8*count<=w2n next<=w2n Yy /\
copy_bindings u tab hdr cap lanes /\memaddrs u=memaddrs s /\Yh7S s u hdr hp cap lanes c src /\
evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M H Al L Floor(T & Nn & C & S) (Slot & Asrc & Ext)Run count next.
assert(W:eval s(Yeja c)=Some(ValWord(n2w(8*YcLX lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(Ya4G s _ _ _ _ C W)as Length.
replace((cap+1)*(8*YcLX lanes c))with(8*count)in Length by(unfold count,Ybpw;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n Yy)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(YkNI s t(YdnZ c)(YaNb c)_(copy_schedule cs)hp tab hdr src count ret
M H L Al Asrc Ext Max ltac:(destruct c;cbn[YaNb];lia)
ltac:(destruct c;discriminate)ltac:(destruct c;discriminate)T Nn Slot Length
ltac:(intros;destruct c;cbn[YaBq YdnZ Yeja eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity)Run)
as(u & last & Mu & Hu & Fit & Lu & D & Slot' & Keep & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,Ya;rewrite Lu;destruct c;cbn[YdnZ];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj(conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End Qb83.

Module QcD6.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Qb83 QaJ QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=
match cs with[]=>Yo t hp |c::rest=>
let count:=Ybpw cap lanes c in let next:=Yaa hp(n2w(8*count))in
w2n hp+8*count<=w2n next<=w2n Yy /\Yaj t hdr(YaNb c)hp /\
copied_words s t(src c)hp count /\array_images s t hdr next cap lanes src rest end.
Definition YjY3 hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(YaNb c):word 64)%w.
Lemma Yb4J c:YaNb c+8<=88.
Proof. destruct c;vm_compute;discriminate || reflexivity. Qed.
Lemma YjQd c d:YaNb c=YaNb d ->c=d.
Proof. destruct c,d;congruence || discriminate. Qed.
Lemma Yfri {F}(s u last t:state 64 F)hdr hp cap lanes src cs:
Yl t=Yl last ->
(forall c,List.In c cs ->copied_words s u(src c)(src c)(Ybpw cap lanes c)) ->
array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.

intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold Yo;change(FLOOKUP(globals(Yl t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit & Slot & Image & Tail);split;[exact Fit|split].
+ change(Yaj(Yl t)hdr(YaNb c)hp);rewrite Frame;exact Slot.
+ split;[intros i I;rewrite(f_equal(fun z=>memory z(hp+n2w(8*i))%w)Frame : memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem Yiat {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n hdr+88<=w2n hp ->
w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs ->
(forall c,List.In c cs ->YbWv s tab hdr cap lanes c(src c)) ->
evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hdr /\array_images s t hdr hp cap lanes src cs /\
forall a,w2n a+8<=w2n hp ->YjY3 hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_ & Nn & _);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot & Asrc & Ext).
destruct(Yk3d s t tab hdr hp cap lanes c cs(src c)ret M H Al L Floor B
(conj Slot(conj Asrc(N.le_trans _(w2n hdr) (w2n hp)Ext ltac:(lia))))Run)
as(u & last & Mu & Hu & Au & Fit & Bu & Du & (New & Image & Keep) & Tail & Frame).
set(count:=Ybpw cap lanes c)in *;set(next:=Yaa hp(n2w(8*count)))in *.
assert(Small:=Yb4J c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->YbWv u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] & Align & Bound).
split;[split;[rewrite Du;exact Dom|unfold Yj;rewrite Below;[exact Cell|pose proof(Yb4J d);
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au(proj2 Fit)ltac:(lia)Tab Bu NoDup Src Tail)as(R & Images & Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yl t)a=memory(Yl last)a);now rewrite Frame. }
split;[exact R|split].
+ cbn[array_images];fold count next;split;[exact Fit|split].
* destruct New as(D & Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold Yj;rewrite Final,Old;[exact Written|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(Yb4J d).
rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply YjQd;lia);exact In.
* split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(Yb4J d).
rewrite !Yq in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply Yfri;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_ & _ & Bound).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
+ intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End QcD6.

Module QcV1.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import QcD5 Qb83 QcD6 QaJ QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcKi:=[key_array;node_array;order_array].
Theorem YkNE {F}(s t:state 64 F)tab hp cap lanes src ret:
mapped s ->Yo s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n Yy ->w2n tab+88<=w2n hp ->
Ya s(strlit "t")tab ->Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w(8*lanes)) ->
(forall c,YbWv s tab hp cap lanes c(src c)) ->
evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\array_images s t hp(Yaa hp(n2w 88))cap lanes src YcKi /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(YgVL s t tab hp cap(8*lanes)ret M H L Al At Tab T Cap Str Run)
as(u & last & Mu & Hu & Fit & Tu & Nu & Cu & Su & Old & Image & Tail & Frame).
set(next:=Yaa hp(n2w 88))in *.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(Yl t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c YcKi ->YbWv u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] & Align & Ext);split;[split;[rewrite Du;exact D|unfold Yj;rewrite Old;[exact Cell|pose proof(Yb4J c);
rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite YhSv in Tail.
assert(Dist:List.NoDup YcKi)by(repeat constructor;cbn;intuition discriminate).
destruct(Yiat u last tab hp next cap lanes src YcKi ret Mu Hu ltac:(apply aligned_align)
(proj2 Fit)(proj1 Fit)Tab(conj Tu(conj Nu(conj Cu Su)))Dist Sources Tail)as(R & Arrays & Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(Yl t)a=memory(Yl last)a);now rewrite Frame. }
split;[exact R|split].
- eapply Yfri;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_ & _ & Ext);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite Yq by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(Yb4J c);rewrite !Yq in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[YaNb]in Eq;lia.
+ intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(Yb4J c);
rewrite Yq in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End QcV1.

Module QcD7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import QcV1 QcD6 Qb83 Qe0 Qa4 QaG Qar Qds Qc9 QbkR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdTT row c:=let a:=table_arrays_at row in match c with
|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.

Theorem YgXt {F}(s:state 64 F)hp row:
mapped s ->Ybb s hp row ->
let tab:=Yv row in let lanes:=table_lanes row in let cap:=YcT(table_arrays_at row)in
aligned 3 tab /\w2n tab+88<=w2n hp /\Yaj s tab 80(n2w cap) /\Yaj s tab 8(n2w(8*lanes)) /\
forall c,YbWv s tab hp cap lanes c(YdTT row c).
Proof.
intros M(_ & Width & Wide & Half & Ak & An & Ao & End & pos & next & live & slots & Layout & Header & _)tab lanes cap.
fold cap in End,Layout,Header;unfold YdP in Layout.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pos & Sz & [D _] & S & K & Nn & P & O).
assert(At:aligned 3 tab).
{ apply Yb3p;rewrite <-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold YbWv;cbn[YdTT YaNb Ybpw YcLX];
split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];
unfold table_stride in Kn;unfold lanes,Ybpw;cbn[YcLX];nia.
Qed.
Theorem YkSd {F}(s t:state 64 F)hp row ret:
mapped s ->Ybb s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya s(strlit "t")(Yv row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let cap:=YcT(table_arrays_at row)in let lanes:=table_lanes row in
ret=ValWord hp /\array_images s t hp(Yaa hp(n2w 88))cap lanes(YdTT row)YcKi /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(Yv row+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(YgXt s hp row M Ready)as(At & Low & Cap & Str & Src).
exact(YkNE s t(Yv row)hp cap lanes(YdTT row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End QcD7.

Module QdmX.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import SourceSemantics Parameters.
Import QkU Q1E QaoI QcpV Qjd Q2w QbRI QAb QZ QaJ Qd0 Qbd Qea Qk3 QcfN.
Open Scope N_scope.
Lemma Yi7M {F}(s t:state 64 F)old new cap:
copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(Ye8 new i)=memory s(Ye8 old i).
Proof. intros Copy i Ix;rewrite !YagQ;apply Copy;lia. Qed.
Lemma Yi7L {F}(s t:state 64 F)old new cap:
mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->
copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->
memory t(YbJ new i(n2w off))=memory s(YbJ old i(n2w off)) /\memaddrs t(YbJ new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j /\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j & -> & J);rewrite !YbTZ;split;[apply Copy;lia|].
rewrite(proj2 M);apply Y5E;assert(Small:scratchStart<dimword 64)by reflexivity;
try(rewrite Yq by lia;lia);apply Ycfl;[exact Al|lia|lia].
Qed.
Theorem Yi7K {F}(s t:state 64 F)old new cap lanes size:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->
sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->
sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->
copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->
Yc6 t(slot_address new i(8*lanes))q=Yc6 s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(Ye8 new idx)=memory s(Ye8 old idx)).
{ intros;rewrite !YagQ;apply Copy;assumption. }
pose proof(YgSd s t old new((cap+1)*lanes)M Mt End Ao An Bo ltac:(nia)Bn ltac:(nia)Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _(8*lanes)Ix)as Off.
unfold Yc6;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End QdmX.

Module QdmY.
Import Base Classical.
Import words.
Import panSem.
Import QaCe QgP QaAx Q80 QLr Qea QaEv.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:YCi)nodes moved root bits live tag :
journal_parent_links(memory s)nodes root bits live tag ->
Yqv s nodes bits live tag ->live root ->
(forall i off,live i ->List.In off[0;8;16;24] -> m(YbJ moved i(n2w off))=memory s(YbJ nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->List.In off[0;8;16;24] ->Yfz m moved i off=Yfz(memory s)nodes i off).
{ intros i off L Fit;unfold Yfz;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(cbn;auto));exact Top.
- intros i off L Int Lane;assert(Fit:List.In off[0;8;16;24])by(destruct Lane;subst;cbn;auto).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_ & _ & Edges);destruct(Edges Int)as(l & h & A & B & LL & HH & _).
assert(Child:live(Yfz(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A);exact LL|
rewrite(Y4c _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(cbn;auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(cbn;auto)),(Field i 16 L ltac:(cbn;auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(cbn;auto)).
destruct(Parent i L D)as(P & I & Edge).
rewrite(Field _ 8 P ltac:(cbn;auto)),(Field _ 16 P ltac:(cbn;auto));auto.
Qed.

Import Qd0 Qaja.
Lemma Yh8U {F}(s t:state 64 F)nodes moved order fresh pos bits live tag:
YaHN(memory s)nodes order pos live tag bits ->
(forall j,w2n j<w2n pos ->memory t(Ye8 fresh j)=memory s(Ye8 order j)) ->
(forall i,live i ->memory t(YbJ moved i(n2w 16))=memory s(YbJ nodes i(n2w 16))) ->
YaHN(memory t)moved fresh pos live tag bits.
Proof.
intros Rows Order Node j J;destruct(Rows j J)as(i & Addr & Live & Tag & Idx).
exists i;split;[rewrite Order by exact J;exact Addr|split;[exact Live|split;[exact Tag|]]].
unfold Yfz;rewrite Node by exact Live;exact Idx.
Qed.
End QdmY.

Module QcD8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import SourceSemantics Parameters.
Import QcD7 QdmX QcD5 Qb83 QcD6 QcV1 Qe0 Qa4 QaG Qar Qds Qc9 QbkR QcD QY QaJ QZ QbRI QAb Qra Qja QHy Qmi QkU Qd0 Qbea Qea Qbd QiL QgP Qk3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YjJV {F}(s t:state 64 F)old new slots:
pool_links s old slots ->(forall i,List.In i slots ->memory t(YbJ new i(n2w 0))=memory s(YbJ old i(n2w 0))) ->
pool_links t new slots.
Proof.
induction slots as[|i rest IH];intros Links Same;[exact I|].
destruct Links as(Head & Tail);split;[unfold Yfa;rewrite Same by(now left);exact Head|].
apply IH;[exact Tail|intros;apply Same;now right].
Qed.
Definition Ycjf row hp keys nodes order:table_instance:=
{|Yv:=hp;Yas:=Yas row;table_lanes:=table_lanes row;
table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=array_half(table_arrays_at row)|}|}.
Import QFL QVm QnD QdmY Qaja QaCe.
Definition Yefq {F}(strong:bool)(s:state 64 F)row pos next live slots:=
let tab:=Yv row in let a:=table_arrays_at row in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas row in let stride:=table_stride row in let cap:=YcT a in
YdP s tab(array_keys a)ns ord pos size stride cap /\ Ydj s tab(Yri slots)next cap stride /\
YuG s tab ns next live slots /\YsZ pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\Yd5 s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,
YyW s tab ns ord root size pos cap live tag(fun i=>slot_address(array_keys a)i stride) /\
(if strong then journal_parent_links(memory s)ns root(n2w size*n2w 8)%w live tag /\
YaHN(memory s)ns ord pos live tag(n2w size*n2w 8)%w else True))).
Theorem YkGb(strong:bool) {F}(s t:state 64 F)hp row ret pos next live slots:
mapped s ->Ybb s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya s(strlit "t")(Yv row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
Yefq strong s row pos next live slots ->
exists keys nodes ord stop,ret=ValWord hp /\Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy /\
(sourceBase<=w2n hp /\aligned 3 keys /\aligned 3 nodes /\aligned 3 ord /\w2n ord+(YcT(table_arrays_at row)+1)*8<=w2n stop) /\
Yefq strong t(Ycjf row hp keys nodes ord)pos next live slots /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run(Layout & Head & Pool & Balance & Nx & Bound & Shape).
destruct(YkSd s t hp row ret M Ready H Al L T Run)as(R & Images & Header & Older).
pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Endian.
pose proof(YgXt s hp row M Ready)as(At0 & Low0 & Cap0 & St0 & _).
destruct Ready as(Base & Width & Wide & Min & Akeys & Anodes & Aorder & End & _).
set(tab:=Yv row)in *;set(a:=table_arrays_at row)in *;set(cap:=YcT a)in *;
set(lanes:=table_lanes row)in *;set(size:=Yas row)in *.
change(table_stride row)with(8*lanes)in *.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pc & Sz & Len & Str & K & Nn & Count & O).
set(keys:=Yaa hp(n2w 88)).
set(nodes:=Yaa keys(n2w(8*((cap+1)*lanes)))).
set(ord:=Yaa nodes(n2w(8*((cap+1)*4)))).
set(stop:=Yaa ord(n2w(8*((cap+1)*1)))).
change(w2n keys+8*((cap+1)*lanes)<=w2n nodes<=w2n Yy /\Yaj t hp 32 keys /\copied_words s t(array_keys a)keys((cap+1)*lanes) /\
w2n nodes+8*((cap+1)*4)<=w2n ord<=w2n Yy /\Yaj t hp 40 nodes /\copied_words s t(array_nodes a)nodes((cap+1)*4) /\
w2n ord+8*((cap+1)*1)<=w2n stop<=w2n Yy /\Yaj t hp 48 ord /\copied_words s t(array_order a)ord((cap+1)*1) /\Yo t stop)in Images.
destruct Images as(Kfit & KP & KC & Nfit & NP & NC & Ofit & OP & OC & Stop).
rewrite N.mul_1_r in OC.
assert(Kstart:w2n hp+88<=w2n keys).
{ destruct(YgVL s t tab hp cap(8*lanes)ret M H L Al At0 Low0 T Cap0 St0 Run)as(_ & _ & _ & _ & Fit & _);exact(proj1 Fit). }
assert(Ak:aligned 3 keys)by apply aligned_align;assert(An:aligned 3 nodes)by apply aligned_align;assert(Ao:aligned 3 ord)by apply aligned_align.
assert(B:sourceBase<=w2n hp)by lia.
assert(Ranges:YlR hp nodes ord cap)by(unfold YlR;lia).
assert(HeaderCell:forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->forall w,Yj s tab(8*i)=Word w ->Yaj t hp(8*i)w).
{ intros i I I4 I5 I6 w V;split;[rewrite(proj2 Mt);apply Y5E;change scratchStart with(w2n Yy);
try(rewrite Yq by(pose proof(w2n_lt keys);lia);lia);apply Ycfl;[exact Al|lia|pose proof(w2n_lt keys);lia]|].
unfold Yj;rewrite Header by assumption;exact V. }
assert(Node:=Yi7L s t(array_nodes a)nodes cap Mt ltac:(lia)ltac:(change scratchStart with(w2n Yy);lia)An NC).
assert(Order:=Yi7M s t(array_order a)ord cap OC).
assert(Bits:=Yi7K s t(array_keys a)keys cap lanes size M Mt Endian Akeys Ak ltac:(lia)ltac:(change scratchStart with(w2n Yy);nia)
ltac:(lia)ltac:(change scratchStart with(w2n Yy);nia)Sz KC).
assert(Span:w2n ord+(cap+1)*8<=w2n stop)by lia.
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[apply aligned_align|split;[exact(proj2 Ofit)|split;[exact(conj B(conj Ak(conj An(conj Ao Span))))|split;[|exact Older]]]]]].
assert(Slot:forall i v,i<11 ->i<>4 ->i<>5 ->i<>6 ->Yaj s tab(8*i)v ->Yaj t hp(8*i)v).
{ intros i v A D E G[_ V];exact(HeaderCell i A D E G v V). }
assert(Len':Yaj t hp 0(n2w size))by exact(Slot 0 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len).
assert(S':Yaj t hp 8(n2w(8*lanes)))by exact(Slot 1 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Str).
assert(C':Yaj t hp 24 pos)by exact(Slot 3 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Count).
assert(KeySpace:w2n keys+(cap+1)*(8*lanes)<=w2n nodes)by nia.
split;[exact(conj Ranges(conj Kstart(conj KeySpace(conj Pc(conj Sz(conj Len'(conj S'(conj KP(conj NP(conj C' OP))))))))))|].
assert(Head':Ydj t hp(Yri slots)next cap(8*lanes)).
{ intros off v Case;pose proof(Head off v Case)as P;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(Slot 9 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|
exact(Slot 8 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|
exact(Slot 10 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)P)|exact S']. }
split;[exact Head'|split].
- destruct Pool as(Free & ND & All & Links);split;[apply Head';left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YjJV s t(array_nodes a)nodes slots Links);intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In)).
exact(proj1(Node i 0 ltac:(lia)(or_introl eq_refl))).
- split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Z & Empty & None)|(Pos & root & tag & (Idx & Part & Prefix) & Journal)].
+ left;split;[exact Z|split;[|exact None]];exact(proj2(HeaderCell 7 eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)_ Empty)).
+ right;split;[exact Pos|exists root,tag];destruct Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
assert(Root':Yaj t hp 56 root)by exact(Slot 7 _ eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Root).
split.
2:{ destruct strong;[|exact Logic.I];destruct Journal as(Parents & OrderIx);split.
- apply(copied_journal_parents s(memory t)(array_nodes a)nodes root _ live tag Parents(proj1 Tree)(proj1(proj2 Tree))).
intros i off Alive In;pose proof(Bound i Alive);exact(proj1(Node i off ltac:(lia)In)).
- apply(Yh8U s t(array_nodes a)nodes(array_order a)ord pos _ live tag OrderIx);
[intros;apply Order;lia|intros i Alive;pose proof(Bound i Alive);exact(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))]. }
split.
* split;[exact Ranges|split;[exact Pc|split;[exact Len'|split;[exact C'|split;[exact NP|split;[exact OP|split;[exact Root'|split]]]]]]].
-- apply(YgYc s t(array_nodes a)nodes _ _ _ _ _ Tree);intros i off Alive In;pose proof(Bound i Alive).
destruct(Node i off ltac:(lia)In);auto.
-- intros j J;destruct(Rows j J)as(i & Mem & Alive);exists i;split;[rewrite Order by lia;exact Mem|exact Alive].
* pose proof(proj1 Tree)as Tree0;rewrite word_mul_n2w in Tree0.
apply(YccZ s t(array_nodes a)nodes(n2w(size*8))live tag Tree0
(fun i=>slot_address(array_keys a)i(8*lanes))(fun i=>slot_address keys i(8*lanes)));
[| |exact Part|exact Prefix].
-- intros i side Alive _;pose proof(Bound i Alive);unfold YjY;destruct side;
[rewrite(proj1(Node i 16 ltac:(lia)ltac:(cbn;auto)))|rewrite(proj1(Node i 8 ltac:(lia)ltac:(cbn;auto)))];reflexivity.
-- intros i q Alive _ Cut;pose proof(Bound i Alive);apply Bits;[lia|rewrite w2n_n2w in Cut;pose proof(N.Div0.mod_le(size*8)(dimword 64));lia].
Qed.

Lemma YlfU {F}(strong:bool)(s:state 64 F)hp row:
Ybb s hp row ->(if strong then YCd s row else True) ->
exists pos next live slots,Yefq strong s row pos next live slots.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct strong.
- intros[Empty|(p & n & ls & tag & free & root & Pos & L & H & P & B & N & V & (Idx & Parents & Rows) & Part & Prefix)].
+ exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(_ & root & tag & Idx & _)];[left;exact E|exfalso].
destruct Idx as(_ & _ & _ & _ & _ & _ & [_ Cell] & (_ & Root & _) & _).
unfold Yd5 in Empty;rewrite Empty in Cell;injection Cell as <-;specialize(Bound _ Root);change(w2n(n2w 0:word 64))with 0 in Bound;lia.
+ exists p,n,ls,free;split;[exact L|split;[exact H|split;[exact P|split;[exact B|split;[exact N|split;[exact V|]]]]]].
right;split;[exact Pos|exists root,tag;exact(conj(conj Idx(conj Part Prefix))(conj Parents Rows))].
- intros _;exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(P & root & tag & Ix)];[left;exact E|right;split;[exact P|exists root,tag;exact(conj Ix Logic.I)]].
Qed.

Theorem Ye1r {F}(strong:bool)(s t:state 64 F)hp row ret:
mapped s ->Ybb s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya s(strlit "t")(Yv row) ->evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
(if strong then YCd s row else True) ->
exists keys nodes ord stop,ret=ValWord hp /\Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy /\
let copied:=Ycjf row hp keys nodes ord in
Ybb t stop copied /\(if strong then YCd t copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run Mode.
destruct(YlfU strong s hp row Ready Mode)as(pos & next & live & slots & Input).
destruct(YkGb strong s t hp row ret pos next live slots M Ready H Al L T Run Input)as(keys & nodes & ord & stop & R & Stop & Az & E & (B & Ak & An & Ao & End) & (Lay & Head & Pool & Bal & Nx & Bound & Shape) & Old).
destruct Ready as(_ & Width & Wide & Min & _).
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[exact Az|split;[exact E|split]]]].
- split;[exact B|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[Empty|(Pos & root & tag & Ix & J)];[left;exact Empty|right;split;[exact Pos|exists root,tag;exact Ix]].
- split;[|exact Old];destruct strong;[|exact Logic.I].
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & (Idx & Part & Prefix) & Parents & Rows)];[left;exact Empty|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound(conj(conj Idx(conj Parents Rows))(conj Part Prefix))))))))].
Qed.
End QcD8.

Module Qavk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import extra.
Import QcD8 Qk2 QaG Qar Qe0 Qa4 Qcd QnD QbL Qak Qa3 QJ Qd9 QY Qaq QwO Qh6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YDN:prog 64:=match Yh guestFn_compute_state_root with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example copy_decl:FLOOKUP Yi(strlit "htab_copy")=Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Ya7Y {F}(s t:state 64 F)hp row:
Ybb s hp row ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Ybb t hp row.
Proof.
intros(Base & Width & Wide & Content)D End Mem;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t hp hp _ _ _(table_lanes row)_ Content(N.le_refl _)Width eq_refl D End).
intros;now rewrite Mem.
Qed.
Local Lemma YdjD {F} k sh f args tail(s caller:state 64 F)target:
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)s target caller ->
exists body ls rt val z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let u:=set_var k val(set_locals(locals s)z)in
lreach(DecCall k sh f args tail)s tail u /\lreach tail u target caller.
Proof.
intros Diff Visit;destruct(lreach_first _ _ _ _ Visit)as[(Eq & _)|(q & u & Edge & Tail)];[contradiction|].
inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[exact(lrs _ _ _ _ _ _(lr0 _ _)Edge)|eassumption]]].
Qed.
Theorem YkrY(strong:bool) {F}(s caller:state 64 F)hp row bs target:
(if strong then YCd s row else True) ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ybb s hp row ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yaj s bs 72(Yv row) ->
target<>Yh guestFn_compute_state_root ->lreach(Yh guestFn_compute_state_root)s target caller ->
exists u copied stop,Yv copied=hp /\Yas copied=Yas row /\Ya u(strlit "cache")hp /\
mapped u /\Yo u stop /\aligned 3 stop /\w2n stop<=w2n Yy /\Ybb u stop copied /\(if strong then YCd u copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\lreach(Yh guestFn_compute_state_root)s YDN u /\lreach YDN u target caller.
Proof.
intros Link M H Al L Ready Bs[Dom Slot]Inside Visit.
assert(Arg:eval s(Ya7(strlit "bs")72)=Some(ValWord(Yv row))).
{ unfold Ya7;cbn[eval];rewrite(Ydy _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold Yj in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(YdjD _ _ _ _ _ s caller target Inside Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Body & Step & Tail).
change(OPT_MMAP(eval s)[Ya7(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ copy_decl Lookup)as(q & [= <-] & T & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:Ybb en hp row)by exact(Ya7Y s en hp row Ready eq_refl eq_refl eq_refl).
assert(Len:if strong then YCd en row else True).
{ destruct strong;[exact(proj2(Yhs s en hp row eq_refl eq_refl eq_refl(conj Ready Link)))|exact Logic.I]. }
destruct(Ye1r strong en z hp row val M Ren H Al L T Body Len)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & Journal & Old).
set(u:=set_var(strlit "cache")(ValWord hp)(set_locals(locals s)z))in *.
exists u,(Ycjf row hp keys nodes ord),stop;split;[reflexivity|split;[reflexivity|split]].
- unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(J:if strong then YCd u(Ycjf row hp keys nodes ord)else True).
{ destruct strong;[exact(proj2(Yhs z u stop _ eq_refl eq_refl eq_refl(conj Rc Journal)))|exact Logic.I]. }
exact(conj(YP _ _ _ _ Body M)(conj Hz(conj Az(conj Limit(conj
(Ya7Y z u stop _ Rc eq_refl eq_refl eq_refl)(conj J(conj Old(conj Step Tail)))))))).
Qed.


Import QdP.
Lemma YcyN {F}(u s:state 64 F)hp q:
Ya u(strlit "cache")hp ->lreach YDN u q s ->Ya s(strlit "cache")hp.
Proof.
intros Addr Site;unfold Ya;rewrite(YiQ(strlit "cache")YDN u q s ltac:(vm_compute;reflexivity)Site);exact Addr.
Qed.

Lemma YfSm {F}(s:state 64 F)hp row base bytes word:
Ybb s hp row ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yv row) ->
YA base bytes word ->YaKM hp row word.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _)Low Size Early Word.
exists base,bytes;split;[exact Low|split;[exact Size|split;[lia|split;[|exact Word]]]].
unfold Ynz,YS;repeat split;left;lia.
Qed.
End Qavk.

Module Qis.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qd1 Qbv Qdf Qh2 QJ Qaf Qao Qbr Qag QN Qa3 Qf2 QaV QCx.


Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ysa(p:prog 64):bool:=
match p with
| Skip | Assign Local _ _ | panLang.Return _ | Raise _ _=>true
| _=>false
end.

Definition Yha {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop)site f args:=
forall s body ls rt r t,lreach root start site s ->P s ->
QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->P t.

Lemma YsG {F} root(start:state 64 F)P site f args:
YcC root start P site f args ->
Yha root start P site f args.
Proof.
intros Frame s body ls rt r t At.
exact(Frame s body ls rt r t(Yac _ _ _ _ At)).
Qed.

Section LexicalInvariant.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis code_start:code start=Yi.
Variable callee:funname->bool.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->
Yha root start P p f args.

Local Definition YvX p:=
forall s r t,lreach root start p s ->P s ->evaluate(p,s)=(r,t) ->YaU r ->P t.

Local Lemma YcYJ p:
Ysa p=true ->YvX p.
Proof.
intros Check s r t At Own Run _.
assert(Read:Ylk(fun _=>false)p=true).
{ destruct p;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false)).
{ unfold read_env;intros f Impossible;discriminate Impossible. }
exact(same s t(Yf6 _ NoCalls p Read s t r(YcV _ _ _ _ code_start At)Run)Own).
Qed.

Local Lemma YgGe g p:
ordinary_with_bytes p=true ->YvX p ->YvX(While g p).
Proof.
intros Safe Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection Run as <- <-;contradiction].
destruct(negb _)eqn:On;[|injection Run as <- <-;exact Own].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(lrs _ _ _ _ _ _ At(l_wbody g p s w G Nz Tick))as Inside.
pose proof(same s(dec_clock s)eq_refl Own)as Entry.
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(YfQ p Safe _ _ _ B)as Ord;destruct v;try contradiction;
injection Run as <- <-;exact(Body _ _ _ Inside Entry B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in *;lia).
exact(IH(clock u)L u eq_refl r t(lrs _ _ _ _ _ _ At(l_wnext g p s w None u G Nz Tick B(or_introl eq_refl)))
(Body _ _ _ Inside Entry B Logic.I)Run Flow).
Qed.

Local Lemma YgGc key sh f args p:
Yha root start P(DecCall key sh f args p)f args ->
YvX p ->YvX(DecCall key sh f args p).
Proof.
intros Call Tail s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shape in Run;[|injection Run as <- <-;contradiction].
apply andb_true_iff in Shape as(A & C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[o v]eqn:Post in Run;injection Run as <- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont key sh f args p s body ls rt value u Enter B A C))as AtNext.
apply(same v);[reflexivity|].
exact(Tail next o v AtNext(same u next eq_refl(Call _ _ _ _ _ _ At Own Enter B Logic.I))Post Flow).
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma YgGd dst f args:
local_destination dst=true ->
Yha root start P(panLang.Call(Some(dst,None))f args)f args ->
YvX(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Call s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
pose proof(Call _ _ _ _ _ _ At Own Enter B Logic.I)as Frame.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in Run;
injection Run as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Frame)end.
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma YbgE p:
YeM Ysa callee p=true ->YvX p.
Proof.
induction p.
all:cbn[YeM Ysa].
all:try lazymatch goal with |- false=true -> _=>intro Check;discriminate Check end.
all:try lazymatch goal with |- true=true -> YvX ?leaf =>
intro Check;exact(YcYJ leaf Check)end.
all:try lazymatch goal with |- context[match ?place with Local=>_ | Global=>_ end] =>
destruct place;intro Check;[apply YcYJ;reflexivity|discriminate Check]end.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply YgGe;[exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|]end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply YgGd;[exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply YgGc;[apply calls;[exact K|split;reflexivity]|auto].
Qed.

Theorem YeYn q t:
YeM Ysa callee root=true ->
P start ->lreach root start q t ->P t.
Proof.
intros Check Init At.
assert(Both:YeM Ysa callee q=true /\P t).
{ induction At as[|p s q t At(Q & Own)Edge];[auto|].
destruct Edge;cbn[YeM Ysa]in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(YbgE p A s None u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[YeM Ysa];now rewrite Ord,B|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(YbgE p B(dec_clock s)None u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+ pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args q)f args Ready(conj eq_refl eq_refl)
s body ls rt(Some(panSem.Return val))u At Own H H0 Logic.I). }
exact(proj2 Both).
Qed.
End LexicalInvariant.
End Qis.

Module QcV2.
Import Base Classical.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax Qa3 QdP QJ Qaf Qao QN QT.

Local Definition YdZc:=Yh guestFn_compute_state_root.
Local Definition no_mark(_:prog 64):=false.
Local Definition Ycuk :=
fun f=>negb(existsb(fun g=>bool_decide(f=g))(map strlit
["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Definition YgrE(p:prog 64):bool:=
match allcalls(strlit "mpt_from_witness")p with[]=>true|_=>false end.
Local Definition YgSE(d:funname*(list(varname*shape)*(prog 64*shape))) :=
negb(Ycuk(fst d)) || YgrE(fst(snd(snd d))).

Local Example replay_call_closure:
forallb(YaE no_mark Ycuk)(functions guestAst)=true /\
excludes_site no_mark Ycuk YdZc=true /\
forallb YgSE(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst.

Local Lemma YkHB f ps p sh:
FLOOKUP Yi f=Some(ps,(p,sh)) ->
Ycuk f=true ->allcalls(strlit "mpt_from_witness")p=[].
Proof.
intros Lookup Allowed.
unfold Yi in Lookup;rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)(proj2(proj2 replay_call_closure))_ Find)as Pass.
unfold YgSE in Pass;cbn[fst snd]in Pass;rewrite Allowed in Pass.
unfold YgrE in Pass.
destruct(allcalls(strlit "mpt_from_witness")p)eqn:Calls;[reflexivity|discriminate Pass].
Qed.

Local Opaque evaluate Yi.

Theorem YgSG {F}(en site:state 64 F)q args:
code en=Yi ->
reached YdZc en q site ->
YJ q(strlit "mpt_from_witness")args ->
lreach YdZc en q site.
Proof.
intros Code Visit Here.
destruct(YNI _ _ _ _ Visit)
as[Local|(p & s & f & actual & b & ls & sh & Route & Call & Enter & Path)];[exact Local|].
destruct replay_call_closure as(Closed & Base & _).
assert(Safe:forall p u,reached YdZc en p u ->excludes_site no_mark Ycuk p=true).
{ intros cmd u Trace;induction Trace;[exact Base|].
exact(YDk _ _ Closed _ _ _ _(YN _ _ Code _ _ Trace)H IHTrace). }
pose proof(Safe _ _ Route)as Pass.
assert(Allowed:Ycuk f=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[<- _];
try destruct o as[[dst[[tag[key handler]]|]]|];
cbn[excludes_site no_mark negb]in Pass;repeat rewrite andb_true_iff in Pass;tauto. }
destruct Enter as(vs & _ & Lookup & _).
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ Route)in Lookup.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:Found;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(Yfo _ _ _ _ _ _ Path Here)as Mentioned.
rewrite(YkHB f ps body ret Found Allowed)in Mentioned.
contradiction.
Qed.
End QcV2.

Module QapX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qis Qd1 Qbv QcV2 Qa3 Qao QJ Qaf Qag QN QU QT QaS.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YaY8(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_copy";"htab_new";"htab_item";"htab_has";"htab_set";"ws_storage_root_of";
"mpt_from_witness";"alloc";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";
"memcpy";"mpt_set";"mpt_root";"ws_get_account_optional";"htab_get";
"encode_account";"cache_get_root"]).

Example replay_invariant_checked:
YeM Ysa YaY8 replay_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition Ypl {F}(en:state 64 F)(ws:word 64)(hi:N)(s:state 64 F):Prop:=
YaG(w2n ws)(globals s) /\
forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory en a.

Lemma YcyS {F}(en s t:state 64 F)ws hi:
Yx t=Yx s ->
Ypl en ws hi s ->Ypl en ws hi t.
Proof.
intros Frame Own;unfold Ypl.
rewrite(f_equal fst Frame:memory t=memory s),(f_equal snd Frame:globals t=globals s).
exact Own.
Qed.

Definition YbOc {F}(en:state 64 F)ws hi:Prop:=
forall p f args,YaY8 f=true ->YJ p f args ->
Yha replay_body en(Ypl en ws hi)p f args.

Theorem YgS1 {F}(en site:state 64 F)ws hi q args:
code en=Yi ->YaG(w2n ws)(globals en) ->
YbOc en ws hi ->
reached replay_body en q site ->YJ q(strlit "mpt_from_witness")args ->
Ypl en ws hi site.
Proof.
intros Code Alloc Calls At Here.
pose proof(YgSG en site q args Code At Here)as Local.
refine(YeYn replay_body en(Ypl en ws hi)
(fun s t Frame Own=>YcyS en s t ws hi Frame Own)Code YaY8 Calls q site _ _ Local).
- exact replay_invariant_checked.
- exact(conj Alloc(fun _ _ _=>eq_refl)).
Qed.
End QapX.

Module QdmZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QcV0 QbL QaB Qac QaM QJ Qaf QN QT QU QQ Qa0 Qad Qae Qat.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YdSW {F}(s t:state 64 F)key de se tail hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
evaluate(DecCall key One(strlit "alloc")[de]
(Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
exists n u last,eval s de=Some(ValWord n) /\
mapped u /\Yo u(Yaa hp n) /\w2n hp+w2n n<=w2n(Yaa hp n) /\
w2n(Yaa hp n)<=w2n Yy /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord(Yaa hp n))) /\
locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Map Heap Limit Size Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(YdK(set_locals ls(dec_clock s))allocated n value(proj1 Map)Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(Yo s p)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(YaB(discard "memcpy"[Var Local key;se;de])tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(YgWC before u _ _ _ hp n Mb Destination Length ltac:(lia)Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(Yaa hp n))))by exact(eq_trans Frame Globals).
exists n,u,done_;split;[exact Nval|split;[exact(YP _ _ _ _ Copy Mb)|split]].
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[exact Space|split;[exact Top|split;[exact Gu|]]].
split.
+ rewrite(Yhv _ _ _ _ Copy);reflexivity.
+ split;[|exact(conj TailRun eq_refl)].
intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
Qed.
End QdmZ.

Module QcV3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdmZ QU QT QN Qaf QJ Qac QQ QaB QaX Qc7 QZ QaJ Qad Qae.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Ydog off key:prog 64:=
Store(Op asm.Add[Var Local(strlit "n");Const(n2w off)])(Var Local(strlit key)).

Local Lemma Yeju {F}(s t:state 64 F)base off key:
mapped s ->Ya s(strlit "n")base ->w2n base+off<dimword 64 ->
evaluate(Ydog off key,s)=(None,t) ->
mapped t /\globals t=globals s /\locals t=locals s /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Map N Fit Run.
split;[exact(YP _ _ _ _ Run Map)|].
destruct(Ybi _ _ _ _ Run)as(Local & Global).
split;[exact Global|split;[exact Local|]].
intros a Older.
eapply(Ysh s t _ _(base+n2w off)%w(w2n base)Map);[| |exact Run|lia].
- cbn[eval OPT_MMAP];rewrite N.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite Yq by exact Fit;lia.
Qed.

Local Definition Ydov stride:exp 64:=
Panop Mul[Op asm.Add[Var Local(strlit "nodecap");Const(n2w 1)];stride].

Local Ltac copy_length_same :=
intros z value;cbn[Ydov eval OPT_MMAP set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE;reflexivity.

Theorem YgXi {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
exists next,ret=ValWord hp /\Yo t next /\w2n hp+88<=w2n next<=w2n Yy /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Heap Limit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cap & finished1 & _ & Body1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body1)as(stride & finished2 & _ & Body2 & ->).
set(en:=set_var(strlit "stride")stride(set_var(strlit "nodecap")cap s))in *.
destruct(YdSW en finished2(strlit "n")(Const(n2w 88))_ _ hp ret Map Heap Limit
ltac:(copy_length_same)Body2)as(n0 & header & last0 & N0 & Mh & Hh & G0 & C0 & Gh & Lh & Wh & Rest0 & Exit0).
change(Some(ValWord(n2w 88:word 64))=Some(ValWord n0))in N0;injection N0 as <-.
set(hp1:=Yaa hp(n2w 88))in *.
change(w2n(n2w 88:word 64))with 88 in G0.
assert(Header:Ya header(strlit "n")hp)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct(YdSW header last0(strlit "keys")(Ydov(Var Local(strlit "stride")))_ _ hp1 ret Mh Hh C0
ltac:(copy_length_same)Rest0)as(n1 & keys & last1 & _ & Mk & Hk & G1 & C1 & Gk & Lk & Wk & Rest1 & Exit1).
set(hp2:=Yaa hp1 n1)in *.
assert(HkN:Ya keys(strlit "n")hp)by(unfold Ya;rewrite Lk,FLOOKUP_UPDATE;exact Header).
destruct(YaB(Ydog 32 "keys")_ keys last1 ret eq_refl Rest1)
as(keys_written & PutK & Follow1).
destruct(Yeju keys keys_written hp 32 "keys" Mk HkN ltac:(pose proof(w2n_lt hp1);lia)PutK)
as(Mk' & Gk' & Lk' & Wk').
assert(Hk':Yo keys_written hp2)by(unfold Yo;now rewrite Gk').
destruct(YdSW keys_written last1(strlit "nodes")(Ydov(Const(n2w 32)))_ _ hp2 ret Mk' Hk' C1
ltac:(copy_length_same)Follow1)as(n2 & nodes & last2 & _ & Mn & Hn & G2 & C2 & Gn & Ln & Wn & Rest2 & Exit2).
set(hp3:=Yaa hp2 n2)in *.
assert(HnN:Ya nodes(strlit "n")hp)by(unfold Ya;rewrite Ln,FLOOKUP_UPDATE,Lk';exact HkN).
destruct(YaB(Ydog 40 "nodes")_ nodes last2 ret eq_refl Rest2)
as(nodes_written & PutN & Follow2).
destruct(Yeju nodes nodes_written hp 40 "nodes" Mn HnN ltac:(pose proof(w2n_lt hp1);lia)PutN)
as(Mn' & Gn' & Ln' & Wn').
assert(Hn':Yo nodes_written hp3)by(unfold Yo;now rewrite Gn').
destruct(YdSW nodes_written last2(strlit "order")(Ydov(Const(n2w 8)))_ _ hp3 ret Mn' Hn' C2
ltac:(copy_length_same)Follow2)as(n3 & order & last3 & _ & Mo & Ho & G3 & C3 & Go & Lo & Wo & Rest3 & Exit3).
set(hp4:=Yaa hp3 n3)in *.
assert(HoN:Ya order(strlit "n")hp)by(unfold Ya;rewrite Lo,FLOOKUP_UPDATE,Ln';exact HnN).
destruct(YaB(Ydog 48 "order")_ order last3 ret eq_refl Rest3)
as(order_written & PutO & Finish).
destruct(Yeju order order_written hp 48 "order" Mo HoN ltac:(pose proof(w2n_lt hp1);lia)PutO)
as(Mo' & Go' & Lo' & Wo').
assert(LastN:Ya order_written(strlit "n")hp)by(unfold Ya;rewrite Lo';exact HoN).
change(evaluate(panLang.Return(Var Local(strlit "n")),order_written)=(Some(panSem.Return ret),last3))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body eval]in Finish;rewrite LastN in Finish.
assert(Last:ret=ValWord hp /\Yl last3=Yl order_written).
{ destruct(_<=?_)in Finish;[|discriminate Finish].
injection Finish as <- <-;split;reflexivity. }
destruct Last as(Returned & Exit4).
assert(Frame:Yl last0=Yl last3).
{ rewrite Exit1,Exit2,Exit3;reflexivity. }
exists hp4;split;[exact Returned|split].
- unfold Yo;change(FLOOKUP(globals(Yl finished2))(strlit "heap_ptr")=Some(ValWord hp4)).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)(strlit "heap_ptr")=Some(ValWord hp4)).
now rewrite Go'.
- split;[lia|split].
+ intros key Other.
change(FLOOKUP(globals(Yl finished2))key=FLOOKUP(globals s)key).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)key=FLOOKUP(globals s)key).
rewrite Go',Go,FLOOKUP_UPDATE,Gn',Gn,FLOOKUP_UPDATE,Gk',Gk,FLOOKUP_UPDATE,Gh,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[Same|Apart];[congruence|reflexivity].
+ intros a Older.
change(memory(Yl finished2)a=memory s a);rewrite Exit0,Frame,Exit4.
change(memory order_written a=memory s a).
rewrite Wo',Wo,Wn',Wn,Wk',Wk,Wh by lia;reflexivity.
Qed.
End QcV3.

Module Qb84.
Import Base.
Import Ast.
Import QT.
Definition YaIl(local:bool):=if local then Yh guestFn_ws_get_account_optional else Yh guestFn_compute_state_root.
End Qb84.

Module QaBy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QapX Qbv QacU QcV3 QaS Qlm QbP QbL QeV QaV QQ QT QN QJ Qaf Qab Qae Qat Qad QaX.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition YaY7(f:funname):bool:=
bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") ||
bool_decide(f=strlit "htab_copy").

Lemma YgSD f:
YaY7 f=true ->
f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "htab_copy".
Proof.
unfold YaY7;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec;tauto.
Qed.

Lemma YkHh f:
YaY7 f=true ->Yeu f=true.
Proof.
intros IsAllocator;destruct(YgSD f IsAllocator)as[H|[H|H]];
subst f;vm_compute;reflexivity.
Qed.

Lemma Yb9p {F}(s t:state 64 F)f vs pc ls sh hp ret:
YaY7 f=true ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
lookup_code Yi f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YaG(w2n hp)(globals t) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Name M Heap Limit Lookup Run.
destruct(YgSD f Name)as[Alloc|[New|Copy]];subst f.
- destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)
as(bytes & _ & Input & ->).
destruct(YdK(set_locals ls(dec_clock s))t bytes ret(proj1 M)Input Run)
as(old & Old & Grow & Max & _ & Mem & G).
change(Yo s old)in Old;unfold Yo in Old,Heap;rewrite Heap in Old;injection Old as <-.
split.
+ exists(Yaa hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Grow Limit);lia].
+ intros a _;exact(f_equal(fun m=>m a)Mem).
- assert(Decl:FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
split.
+ eapply(YabM(set_locals ls(dec_clock s))t(Yh guestFn_htab_new)_(w2n hp)).
* vm_compute;reflexivity.
* exact M.
* exists hp;exact(conj Heap(conj(N.le_refl _)Limit)).
* exact Run.
* right;exists ret;reflexivity.
+ exact(Yafw(set_locals ls(dec_clock s))t hp ret M Heap Limit Run).
- assert(Decl:FLOOKUP Yi(strlit "htab_copy")=
Some([(strlit "t",One)],(Yh guestFn_htab_copy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YgXi(set_locals ls(dec_clock s))t hp ret M Heap Limit Run)
as(next & _ & Next &(Room & Max) & _ & Words).
split;[exists next;split;[exact Next|lia]|exact Words].
Qed.

Import Qb84.
Theorem Ye5f {F}(local:bool)(en:state 64 F)ws hi q f args:
mapped en ->YaY7 f=true ->
YcC(YaIl local)en(Ypl en ws hi)q f args.
Proof.
intros Map Name s pc ls sh r t At((hp & Heap & Fit & Limit) & Words)Entry Run Flow.
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct r as[[| | | |ret|tag value|evt]|];cbn[Yaf]in Flow;try contradiction.
- destruct Entry as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(Yb9p s t f vs pc ls sh hp ret Name M Heap Limit Lookup Run)
as((next & Next & Grow & Max) & Keep).
split;[exists next;split;[exact Next|lia]|].
intros a Low High;rewrite Keep by lia;exact(Words a Low High).
- subst tag.
pose proof(Yrw s f args pc ls sh(proj1 M)Entry(YkHh f Name))as Quiet.
exact(False_rect _(Yjh(pc,set_locals ls(dec_clock s)) (proj1 M)Quiet _ _ Run value eq_refl)).
Qed.

Theorem YgSC {F}(en:state 64 F)ws hi q f args:
mapped en ->YaY7 f=true ->
YcC replay_body en(Ypl en ws hi)q f args.
Proof. exact(Ye5f false en ws hi q f args). Qed.
End QaBy.

Module Qasv.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QapX Qbv QmM QhY Qac Qag QT QN QJ Qaf.

Local Opaque evaluate Yi.
Local Abbreviation replay_body:=(Yh guestFn_compute_state_root).

Definition Yad7(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_item";"htab_has";"htab_get";"u256_is_zero"]).

Local Definition YeHp(f:funname):bool:=
bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq").

Local Lemma YglH {F}:@Ybu6 F _(fun s=>s)YeHp.
Proof.
intros f IsLookup;apply orb_true_iff in IsLookup as[Leaf|Equal];apply bool_decide_spec in Leaf || apply bool_decide_spec in Equal.
- subst f;eapply(Ya6H _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);
[vm_compute;reflexivity|exact YzV].
- subst f;eapply(Ya6H _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);
[vm_compute;reflexivity|exact YZc].
Qed.

Local Lemma Yate {F}:@Ybu6 F _(fun s=>s)Yad7.
Proof.
intros f Check;unfold Yad7 in Check;cbn[List.map List.existsb]in Check.
repeat rewrite orb_true_iff in Check.
destruct Check as[Item|[Has|[Get|[Zero|Impossible]]]];try discriminate Impossible.
all:match goal with H:bool_decide(?actual=_)=true|-_=>apply bool_decide_spec in H;subst actual end.
- eapply(Ya6H _[(strlit "t",One);(strlit "ordinal",One)]guestFn_htab_item(Comb[One;One;One]));
[vm_compute;reflexivity|apply YIJ;vm_compute;reflexivity].
- eapply(Ya6H _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);
[vm_compute;reflexivity|].
exact(@YBX F _(fun s=>s)YeHp YglH
(Yh guestFn_htab_has)ltac:(vm_compute;reflexivity)).
- eapply(Ya6H _[(strlit "t",One);(strlit "key",One)]guestFn_htab_get(Comb[One;One]));
[vm_compute;reflexivity|].
exact(@YBX F _(fun s=>s)YeHp YglH
(Yh guestFn_htab_get)ltac:(vm_compute;reflexivity)).
- eapply(Ya6H _[(strlit "a",Comb[One;One;One;One])]guestFn_u256_is_zero One);
[vm_compute;reflexivity|apply YIJ;vm_compute;reflexivity].
Qed.

Theorem YkHK {F}(s t:state 64 F)f vs body ls rt r:
code s=Yi ->Yad7 f=true ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yx t=Yx s.
Proof.
intros Code Reader Lookup Run;rewrite Code in Lookup.
exact(f_equal(@Yx F)
(Yate f Reader vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)).
Qed.

Theorem YkHJ {F}(en:state 64 F)ws hi q f args:
code en=Yi ->Yad7 f=true ->
YcC replay_body en(Ypl en ws hi)q f args.
Proof.
intros Code Reader s pc ls sh r t At Own(vs & Args & Lookup & Time)Run _.
pose proof(YN _ _ Code _ _ At)as C;rewrite C in Lookup.
pose proof(Yate f Reader vs pc ls sh Lookup(set_locals ls(dec_clock s))t r C Run)as Eq.
apply(YcyS en s t ws hi);[exact(f_equal(@Yx F)Eq)|exact Own].
Qed.
End Qasv.

Module QaDI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Qbo6 Qavk QaBy Qasv Qcd QeE Qar QaG QaS Qbf QJ QwO Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi.




Lemma YbN6 {F}(s t:state 64 F)hp row stop:
YaM s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YV row b n ->YA b n a ->memory t a=memory s a) ->YaM t stop row.
Proof. intros R H D B Fm;exact(Ya2H t hp stop row(Yed s t hp row R D B Fm)H). Qed.
Lemma YeZU {F}(s t:state 64 F)hp row stop:
YaM s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaM t stop row.
Proof.
intros R Grow D Byte Same;apply(YbN6 s t hp row stop R Grow D Byte).
intros b n a Seg Cell;destruct(proj1 R)as(Base & Width & Wide & Content).
destruct(Ycu s hp _ _ _ _ Content Base Wide b n Seg)as(_ & _ & Top).
apply Same;unfold YA in Cell;lia.
Qed.
End QaDI.

Module QcV4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaxQ QaI QmG QU QQ Qae QN QT QaX Qad Qaf QaB Qac Qat.
Import Qd0 Qazi Qc9 QaG Qar Qa4 Qe0 Qra QZ QaJ Qja.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YfSk {F}(en t:state 64 F)fence row ordinal key value:
Ybb en fence row ->Ya en(strlit "t")(Yv row) ->Ya en(strlit "ordinal")ordinal ->
evaluate(Yh guestFn_htab_item,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;value])),t) ->
w2n key+Yas row+7<=w2n fence.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bounds & Shape)T O Run.
destruct Lay as((_ & NR & _) & _ & KN & Pc & Size & _ & Str & K & _ & Count & Ord).
destruct(Ybgk _ _ _ _ _ _ T O Count Run)as[Bad|(Ix & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(Pos & root & tag & (_ & _ & _ & _ & _ & _ & _ & _ & Rows) & _)];[change(w2n ordinal<0)in Ix;lia|].
destruct(Rows ordinal Ix)as(leaf & Read & Alive);pose proof(Bounds leaf Alive)as Bound.
destruct(Ycp5 _ _ _ _ _ _ _ _ _ T O K Str Ord Read Tail)as(v & Eq);injection Eq as -> _.
rewrite <-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yq.
- pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
- pose proof(w2n_lt fence);pose proof(N.mul_le_mono_r _ _(table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _(proj2 Bound)(proj2 Nx))));nia.
Qed.
End QcV4.

Module Qln.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F)r:evaluate(panLang.Store de ve,s)=(r,t) ->
(r=Some Error /\t=s) \/(r=None /\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v /\
mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as <- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as <- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as <- <-;split;reflexivity].
right;injection E as <- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
 
Lemma ev_store {F} k ve(s t:state 64 F)r(ev a:word 64):evaluate(panLang.Store(Yfl(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->
YG ev ->hcell ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(Ydy s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
destruct(Yf57 ev a Ha)as(j & -> & J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(YBi _ _ _ _ _ _(Yi7u ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma YaLZ {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->
exists b ls rt v z,entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma YKd {F} p q(s t:state 64 F)res:evaluate(Seq p q,s)=(Some res,t) ->
evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma YaoR {F} ex(s t:state 64 F)r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s /\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);
injection E as <- <-;split;try reflexivity;discriminate.
Qed.
Lemma YaSA {F}(x:state 64 F)k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma YalI {F}(x:state 64 F)k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma YT4 {F}(x:state 64 F)c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as <-;eexists;reflexivity. Qed.
 
Theorem Yk8t {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64)ret:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
Yj s ev 144=panSem.Word rd ->Yj s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YG ev ->w2n rec+104<=w2n ev ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(Yi1e ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YKd _ _ _ _ _ E)as[E1|(m & E1 & E2)].
-  
apply YaoU in E1.
destruct(YKd _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YKd _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YKd _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(YaoR _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(Yano _ _ _ _ E1)as(g1 & _ & [(_ & Ex)|(_ & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(YaoR _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !Ysw by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite Ysw by discriminate;exact(Yni _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(Yni _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaB in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=Yi /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(Yano _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(YaLZ _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(Yauw x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YpR x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdK en za(nv+n2w 8)%w(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza)end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite Ysw by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(Yni _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(YaSA _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(YaSA _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(YbWj asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply YaB in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:YaaK w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(YdFV w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(Ybw(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(YKd _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(ev_store 152 _ _ _ _ _ a Es Evw2(YaSA _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(YaSA _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(YaoR _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
 
Theorem Yk8v {F}(s t:state 64 F)(ev ew:word 64)ret:code s=Yi ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->YG ev ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold Yh in E;cbn[guestFn_set_retdata body]in E.
destruct(YKd _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply YaoU in E1.
destruct(YKd _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(YalI _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(YKd _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(YKd _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(YT4 _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(YaoR _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(Yano _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(YaoR _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.
End Qln.

Module Qw6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 


 


 
Lemma Yjl4 {F} root(e u:state 64 F)q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->
c+136<dimword 64 ->lreach root e q u ->YJ q(strlit "keccak256")args ->
forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(Yg7A _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as <-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.


 


 
Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition Ygtf(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt)then match nth_error args pos with
| Some(Var Local x)=>cmem x 32 env
| Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env
| _=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>ob env a && ob(ck(fun k=>keeps_local k a)env)b
| If _ a b=>ob env a && ob env b
| While _ b=>ob(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ob(ck(neqv y)env)b
| DecCall y _ f args b=>Ygtf env f args && ob(cbdc y f args env)b
| panLang.Call o f args=>Ygtf env f args && match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End OTracker.


 
End Qw6.

Module Qw9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition YgJh(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt)then match nth_error args dpos,nth_error args spos with
| Some(Var Local x),Some(Const c)=>cmem x(w2n c)env |_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>qb env a && qb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>qb env a && qb env b
| While _ b=>qb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>qb(ck(neqv y)env)b
| DecCall y _ f args b=>YgJh env f args && qb(cbdc y f args env)b
| panLang.Call o f args=>YgJh env f args && match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End QTracker.
 




 
End Qw9.

Module QmX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w /\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w & Lw & Sw);destruct(B k w Lw)as(w' & Lw' & Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F)x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' & L' & S);rewrite L in L';injection L' as <-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
 
Lemma SP_restore {F}(s u:state 64 F)x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite Ya8p;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite YgK by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem YEb {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->Y54 r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->Y54 rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(YLd _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
-   destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
-   destruct(eval st e);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
-   destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
-   destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+ exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as <- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];
try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl))))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+ exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl)))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
-   destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as <- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D|
(apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)|
(eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End QmX.

Module QCY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz QpD Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YiYt {F}(s:state 64 F)i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma YeKv {F}(s:state 64 F)i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma YVo(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
 
Theorem Yi7A {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(YeKv s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YVo by exact Mk;nia);rewrite YVo by exact Mk;nia.
Qed.
 
End QCY.

Module Qh7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with[]=>None |(y,sh)::r=>if bool_decide(y=x)then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v /\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with[]=>None |(y,c)::r=>if bool_decide(y=x)then Some c else aget r x end.
Lemma YaFj env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
 
Fixpoint cval(e:exp 64):option(word 64):=match e with
| Const w=>Some w
| Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w |_,_=>None end
| Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w |_,_=>None end
| _=>None end.
Lemma YaAA {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as <-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with
| Var Local x=>Some(x,0)
| Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma YcvD {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(YaAA s e2 w C2),(YaAA s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(YaAA s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env |None=>false end.
Lemma Ya22 x n env:cmem x n env=true ->exists c,In(x,c)env /\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma Yc2R {F} H env(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(YcvD s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
 
Fixpoint gform(e:exp 64):option(varname*N):=match e with
| Var Global g=>Some(g,0)
| Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma Ycn6 {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(YaAA s e2 w C2),(YaAA s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(YaAA s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
 
Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition YbZY(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat |None=>false end.
Lemma YiWC {F} H stat(s:state 64 F)e n a:H<dimword 64 ->okG H stat s ->YbZY stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold YbZY in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(Ya22 _ _ _ P)as(r & I & Le);destruct(Ycn6 s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
 
Definition is_const(e:exp 64):bool:=match e with Const _=>true |_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with
| Const _=>Some 1
| Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None |None=>None end
| panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es))else None
| panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh)else None
| Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1
| _=>None end.
Lemma Yh8s {F}(s:state 64 F)es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as <-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0 & A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma Yaik {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;
try solve[cbn[vsize]in V;injection V as <-;cbn[eval]in E;
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);
try discriminate E;
repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E]end;
injection E as <-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as <-.
destruct(So _ _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as <-.
cbn[flatten];exact(Yh8s s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma YWe(a dst:word 64)ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
 
Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with
| Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true)
| Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false)
| _=>None end.
Lemma YeB1 e x i k o:ipat e=Some(x,i,k,o) ->
e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);
injection P as <- <- <- <-;reflexivity.
Qed.
Definition YdBA(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with
| Some(x,i,k,_)=>(n<=?w2n k) && existsb(fun ib=>bool_decide(fst ib=i) && cmem x(snd ib*w2n k)env)ix |None=>false end.
Definition YNq(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n || YdBA env ix e n || YbZY stat e n.
Lemma Yaxy {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->YNq env ix e n=true ->
eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(YiWC H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(Yc2R H env s e n a Hd O P E)|].
unfold YdBA in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(Ya22 _ _ _ Q2)as(r & Ir & Le).
pose proof(YeB1 e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YHu _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Yi7A s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma YiWy g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix |None=>ix end.
Lemma Ya5z {F} g ix(s:state 64 F)w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(YiWy g i c Gp)as ->.
intros i' b iv[Eq|I]L;[injection Eq as <- <-;exact(YiYt s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f args with Some rs=>forallb(fun r=>YNq env ix(fst r)(snd r))rs |None=>false end
else inS f && forallb(fun jr=>match nth_error args(fst jr)with Some e=>YNq env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in
match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end
|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end |None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chk se env ix a && chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chk se env ix a && chk se env ix b
| While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok env ix f args && chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok env ix f args && match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq env ix de(8*n) |None=>false end end
| StoreByte de _=>YNq env ix de 1
| _=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v & L & Sv);destruct(Sp x v L)as(w & Lw & Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma YDD {F} se(s:state 64 F)y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as <-;exists val;split;[exact(Yni _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v & L & Sv');exists v;split;[rewrite Ysw by exact N;exact L|exact Sv'].
Qed.
Lemma Ylal k se x:sget(srem k se)x=if bool_decide(k=x)then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+ apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+ rewrite IH;reflexivity.
Qed.
Lemma Y6G {F} se(s u:state 64 F)k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite Ylal in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma YdqL {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply YgK;exact(Yru x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(YcvD s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(YaFj _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
destruct(Ycn6 s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(YaFj _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma Yh1s se env ix p(s:state 64 F)q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
-   exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(YDD se s x sh val So(eq_sym H1))]]].
+ exact(YdqL H env s x e0 val Hd O(HG _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !YaM1;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YaAA s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
Qed.
Theorem Ydm6 se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Oi' & S');exact(Yh1s se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
 
Lemma Yd0h {F} H se env ix de dv(s:state 64 F)dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->Yi5 de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);exact(Yaxy H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma Yee5 {F} H se env ix de dv(s:state 64 F)dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->
eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(Yaxy H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma Ychu se env ix q f args:chk se env ix q=true ->YJ q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma Yd4V {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(Yaxy H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma Ye4D {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yaxy H env ix s x r a Hd O Oi Og P E).
Qed.
 
Definition params(f:funname):list(varname*shape):=match FLOOKUP Yi f with Some(ps,_)=>ps |None=>[]end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x |None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chk ps(env0 f)[]bd |None=>false end.
End Prov.
Lemma YlUD(fm:fmap varname(v 64))ks vs k:~In k ks ->FLOOKUP(fm |++ ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma YaST(fm:fmap varname(v 64))ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm |++ ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as <-;rewrite YlUD by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma Yby3 se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j & Nj);exists(S j);exact Nj.
Qed.
Lemma YaxX(ps:list(varname*shape))(vs:list(v 64))j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->
nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as <-;injection Nv as <-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma YNu(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma YaIC {A B}(f:A->option B)xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as <-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
chk isW wreq spec inS stat(params f)(env0 spec f)[]bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
Qed.
End Entry.

 
Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
 
Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| act0 q u:lreach rb start q u ->act rb start q u
| act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->YJ p f args ->isW f=false ->entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma YakS p(s:state 64 F)q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(YwQ _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F)f args bd ls rt:YJ p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma Yjv b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(YakS rb start q u(reached_root _ _)R).
- exact(YakS _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F)q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R];
[apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx[]x.
Proof. intros i b iv I;destruct I. Qed.
Theorem Yd8i b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(Ydm6 isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0[]q u Root Ro(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Oip & Sp).
pose proof(Ychu isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(Ye4D isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(Yjv _ _ _ _ A)))as(Si & Bds).
pose proof(YN _ _ C _ _(Yjv _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
refine(Ydm6 isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]q u Ab Ob(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
 
Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act b0 e0 p s /\YJ p f args /\isW f=true /\entry_call s f args bd ls rt /\
reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rw)].
+ destruct(YaGf p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+ right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
 
Theorem Y67 b0 e0 de dv(s:state 64 F)dst v:act b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(Yd8i _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(Yd0h isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(Yjv _ _ _ _ A))Sp D V). Qed.
Theorem YbTm b0 e0 de dv(s:state 64 F)dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(Yd8i _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(Yee5 isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(Yjv _ _ _ _ A))D). Qed.
Theorem YcGF b0 e0 q(s:state 64 F)f args:act b0 e0 q s ->YJ q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(Yd8i _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp).
exact(Yd4V isW wreq spec inS stat H env ix f args s Hd(Ychu isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(Yjv _ _ _ _ A))).
Qed.
 


End Global.
End Qh7.

Module QAN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
 


Definition gapat(a:prog 64):option(varname*exp 64):=match a with
| panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc")then Some(g,x)else None |_=>None end.
Lemma Yf2R a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as <- <-;match goal with B:bool_decide _=true |- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with
| Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) && preserves_key k d(strlit "alloc"))env in
match cval x with Some c=>(g,w2n c)::e' |None=>e' end
| None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>gtrack d env a && gtrack d(gpost d a env)b
| If _ a b=>gtrack d env a && gtrack d env b
| While _ b=>gtrack d(ck(fun k=>gk d k b)env)b
| Dec _ _ _ b=>gtrack d env b
| DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b
| panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match gform de,vsize[]dv with Some(g,c),Some n=>cmem g(c+8*n)env |_,_=>false end end
| StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env |None=>false end
| _=>true end.


Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.








End GT.


 
End QAN.

Module Qpj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition statT:renv:=[(strlit "u256_ws",640);(strlit "sha_pad",128);(strlit "pre_hdr_buf",96);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition YljS(g:varname):list funname:=
if bool_decide(g=strlit "u256_ws")then[strlit "u256_ws_init"]
else if bool_decide(g=strlit "sha_pad")then[strlit "sha256_init"]
else if bool_decide(g=strlit "pre_hdr_buf")then[strlit "evm_init"]
else if bool_decide(g=strlit "b2_v")then[strlit "blake2_init"]
else[strlit "ripemd160_init"].
Definition sallow(g:varname)(f:funname):bool:=negb(memb f(strlit "main"::YljS g)).
 
Example stat_closed:forallb(fun gc=>forallb(entry_ok(fst gc)(sallow(fst gc)))(functions guestAst))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YFC g c:In(g,c)statT ->forallb(entry_ok g(sallow g))(functions guestAst)=true.
Proof. intro I;pose proof stat_closed as A;rewrite forallb_forall in A;exact(A(g,c)I). Qed.
 
Definition root_keeps(rb:prog 64):bool:=forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))rb)statT.
Theorem okG_reached {F} H rb(start:state 64 F):code start=Yi ->root_keeps rb=true ->okG H statT start ->
forall q u,reached rb start q u ->okG H statT u.
Proof.
intros C K O q u R;apply(okG_transfer H statT start u O);intros g c I.
assert(Kg:keeps_key g(sallow g)rb=true)by(unfold root_keeps in K;rewrite forallb_forall in K;exact(K(g,c)I)).
exact(proj2(Yam g(sallow g)(YFC g c I)rb start q u C Kg R)).
Qed.
End Qpj.

Module Qr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition ienv:=list(varname*(N*N)).
Fixpoint iget(ie:ienv)(x:varname):option(N*N):=match ie with[]=>None |(y,b)::r=>if bool_decide(y=x)then Some b else iget r x end.
Definition iok {F}(ie:ienv)(s:state 64 F):=forall x lo hi,In(x,(lo,hi))ie ->exists w,FLOOKUP(locals s)x=Some(ValWord w) /\lo<=w2n w<=hi.
Lemma YbfX ie x b:iget ie x=Some b ->In(x,b)ie.
Proof. induction ie as[|[y c]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
 
Definition rok {F}(rl:list(varname*varname))(s:state 64 F):=forall x y wx wy,In(x,y)rl ->
FLOOKUP(locals s)x=Some(ValWord wx) ->FLOOKUP(locals s)y=Some(ValWord wy) ->w2n wy<=w2n wx.
Definition W64:N:=18446744073709551616.
Definition W63:N:=9223372036854775808.
Fixpoint aev(ie:ienv)(rl:list(varname*varname))(e:exp 64):option(N*N):=match e with
| Const c=>Some(w2n c,w2n c)
| Var Local x=>iget ie x
| Op asm.Add[a;b]=>match aev ie rl a,aev ie rl b with Some(la,ha),Some(lb,hb)=>if ha+hb<?W64 then Some(la+lb,ha+hb)else None |_,_=>None end
| Op asm.Sub[a;b]=>match aev ie rl a,aev ie rl b with
| Some(la,ha),Some(lb,hb)=>if hb<=?la then Some(la-hb,ha-lb)else
match a,b with Var Local x,Var Local y=>if existsb(fun p=>bool_decide(fst p=x) && bool_decide(snd p=y))rl then Some(0,ha-lb)else None |_,_=>None end
|_,_=>None end
| Panop Mul[a;Const k]=>match aev ie rl a with Some(la,ha)=>if ha*w2n k<?W64 then Some(la*w2n k,ha*w2n k)else None |None=>None end
| _=>None end.
Lemma Y7c {F} ie rl(s:state 64 F):iok ie s ->rok rl s ->forall e lo hi v,aev ie rl e=Some(lo,hi) ->eval s e=Some v ->
exists w,v=ValWord w /\lo<=w2n w<=hi.
Proof.
intros O R;fix IH 1;intros e lo hi v A E;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[aev]in A;try discriminate A.
- injection A as <- <-;cbn[eval]in E;injection E as <-;exists c;split;[reflexivity|lia].
- destruct vk;try discriminate A;destruct(O x lo hi(YbfX _ _ _ A))as(w & L & B);cbn[eval]in E;rewrite L in E;injection E as <-;exists w;auto.
- destruct bop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
destruct(ha+hb<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
destruct(YHu _ _ _ _ E)as(wa & wb & Ea & Eb & ->).
destruct(IH a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-;destruct(IH b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
exists(wa+wb)%w;split;[reflexivity|];rewrite wadd by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);destruct(IH b lb hb _ Ab Eb)as(xb & -> & Bb).
cbn in E;injection E as <-.
assert(Sub:forall lo' hi',lo'<=w2n xa-w2n xb<=hi' ->w2n xb<=w2n xa ->exists w,ValWord(word_sub xa xb)=ValWord w /\lo'<=w2n w<=hi').
{ intros lo' hi' Bd Le;exists(word_sub xa xb);split;[reflexivity|];rewrite word_sub_w2n;[lia|apply WORD_LS;exact Le]. }
destruct(hb<=?la)eqn:Hl;[apply N.leb_le in Hl;injection A as <- <-;apply Sub;lia|].
destruct a as[ |vka xa'| | | | | | | | | | | | | |];try discriminate A;destruct vka;try discriminate A;
destruct b as[ |vkb xb'| | | | | | | | | | | | | |];try discriminate A;destruct vkb;try discriminate A.
destruct(existsb _ rl)eqn:Ex;[|discriminate A];injection A as <- <-.
apply existsb_exists in Ex as([x0 y0] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1,Q2;cbn in Q1,Q2;subst.
cbn[eval]in Ea,Eb;pose proof(R _ _ _ _ I Ea Eb)as Le;apply Sub;lia.
- destruct pop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
2:{ destruct b;discriminate A. }
destruct b as[k| | | | | | | | | | | | | | |];try discriminate A.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(ha*w2n k<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);cbn in E;injection E as <-.
exists(xa*k)%w;split;[reflexivity|];rewrite YVo by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
 
Definition ikill(x:varname)(ie:ienv):ienv:=filter(fun p=>negb(bool_decide(fst p=x)))ie.
Definition iset(ie:ienv)(x:varname)(b:N*N):ienv:=(x,b)::ikill x ie.
Definition iassign(ie:ienv)(rl:list(varname*varname))(x:varname)(e:exp 64):ienv:=
match aev ie rl e with Some b=>iset ie x b |None=>ikill x ie end.
Definition ijoin(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with Some(l2,h2)=>[(fst p,(N.min(fst(snd p))l2,N.max(snd(snd p))h2))] |None=>[]end)a.
Definition isub(a b:ienv):bool:=forallb(fun p=>match iget a(fst p)with Some(l,h)=>(fst(snd p)<=?l) && (h<=?snd(snd p)) |None=>false end)b.
Definition ikeep(pr:varname->bool)(ie:ienv):ienv:=filter(fun p=>pr(fst p))ie.
Lemma Yji2 {F} pr ie(s u:state 64 F):iok ie s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikeep pr ie)u.
Proof. intros O K x lo hi I;unfold ikeep in I;apply filter_In in I as(I & P);cbn in P;rewrite(K x P);exact(O x lo hi I). Qed.
Lemma Y1g {F} x ie(s u:state 64 F):iok ie s ->(forall k,k<>x ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikill x ie)u.
Proof.
intros O K y lo hi I;unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:y<>x)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite(K y N);exact(O y lo hi I).
Qed.
Lemma YaWm {F} x b ie(s:state 64 F)w:iok ie s ->fst b<=w2n w<=snd b ->iok(iset ie x b)(set_var x(ValWord w)s).
Proof.
intros O B y lo hi[Eq|I].
- injection Eq as <- Eb;subst b;exists w;split;[exact(Yni _ _ _)|exact B].
- unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:x<>y)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite Ysw by exact N;exact(O y lo hi I).
Qed.
Lemma Ygc3 {F} a b(s:state 64 F):iok a s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma Ygc4 {F} a b(s:state 64 F):iok b s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|]eqn:G;[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l2 h2(YbfX _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma Ya5w {F} a b(s:state 64 F):isub a b=true ->iok a s ->iok b s.
Proof.
intros Sb O x lo hi I;unfold isub in Sb;rewrite forallb_forall in Sb;pose proof(Sb _ I)as P;cbn in P.
destruct(iget a x)as[[l h]|]eqn:G;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(O x l h(YbfX _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
 
Section Post.
Variable rl:list(varname*varname).
Definition refT(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Lower a b=>
let ie1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie |_,_=>ie end |_=>ie end in
match a with Var Local x=>match aev ie rl b,iget ie1 x with Some(_,hb),Some(lx,hx)=>if(1<=?hb) && (lx<=?hb-1)then iset ie1 x(lx,N.min hx(hb-1))else ie1 |_,_=>ie1 end |_=>ie1 end
| Cmp asm.Less(Var Local x)b=>match aev ie rl b,iget ie x with
| Some(_,hb),Some(lx,hx)=>if(hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1)then iset ie x(lx,N.min hx(hb-1))else ie |_,_=>ie end
| _=>ie end.
Lemma lower_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Lower a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n va<w2n vb.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exact(proj1(WORD_LO va vb)Lo)|subst w;contradiction Nz;reflexivity].
Qed.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Lemma lt_small(va vb:word 64):word_lt va vb=true ->w2n va<W63 ->w2n vb<W63 ->w2n va<w2n vb.
Proof.
intros Lt A B;rewrite word_lt_Zs in Lt;unfold Zs in Lt;change(INT_MIN 64)with W63 in Lt;unfold W63 in *.
destruct(N.leb_spec 9223372036854775808(w2n va));[lia|];destruct(N.leb_spec 9223372036854775808(w2n vb));[lia|].
apply Z.ltb_lt in Lt;lia.
Qed.
Lemma refT_ok {F} g ie(s:state 64 F)w:iok ie s ->rok rl s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->iok(refT g ie)s.
Proof.
intros O R G Nz;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
2:{ destruct(less_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT];destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O].
destruct((hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1))eqn:Cond;[|exact O].
repeat rewrite andb_true_iff in Cond;destruct Cond as(((C1 & C2) & _) & _);apply N.ltb_lt in C1,C2.
destruct(Y7c ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O x lx hx(YbfX _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
pose proof(lt_small va vb Lt ltac:(lia)ltac:(lia))as Ltn.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
destruct(lower_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT].
set(I1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy)else ie |_,_=>ie end |_=>ie end).
assert(O1:iok I1 s).
{ unfold I1;destruct b as[ |vk y| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|exact O];destruct(iget ie y)as[[ly hy]|]eqn:Gy;[|exact O];destruct(la+1<=?hy)eqn:Le;[|exact O].
apply N.leb_le in Le;destruct(Y7c ie rl s O R a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-.
destruct(O y ly hy(YbfX _ _ _ Gy))as(wy & Ly & By);cbn[eval]in Eb;rewrite Ly in Eb;injection Eb as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists vb;split;[exact Ly|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
clearbody I1.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O1;destruct vk;try exact O1.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O1].
destruct(iget I1 x)as[[lx hx]|]eqn:Gx;[|exact O1];destruct((1<=?hb) && (lx<=?hb-1))eqn:C;[|exact O1].
apply andb_true_iff in C as(_ & C);apply N.leb_le in C.
destruct(Y7c ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O1 x lx hx(YbfX _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O1 z lo hi I).
Qed.
 
Definition refF(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Equal(Var Local x)(Const c)=>match iget ie x with Some(lx,hx)=>if(lx=?w2n c) && (lx+1<=?hx)then iset ie x(lx+1,hx)else ie |None=>ie end
| _=>ie end.
Lemma refF_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refF g ie)s.
Proof.
intros O G;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O;destruct b as[c| | | | | | | | | | | | | | |];try exact O.
cbn[refF];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O];destruct((lx=?w2n c) && (lx+1<=?hx))eqn:C;[|exact O].
apply andb_true_iff in C as(C1 & C2);apply N.eqb_eq in C1;apply N.leb_le in C2.
destruct(O x lx hx(YbfX _ _ _ Gx))as(wx & Lx & Bx).
cbn[eval]in G;rewrite Lx in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Ne:wx<>c)by(intro Q;subst;rewrite bool_decide_eq_true_2 in G by reflexivity;vm_compute in G;discriminate G).
assert(Nw:w2n wx<>w2n c)by(intro Q;apply Ne;apply w2n_11;exact Q).
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists wx;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I).
Qed.
End Post.
 
 
Definition iwiden(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with
| Some(l2,h2)=>[(fst p,(if l2<?fst(snd p)then 0 else fst(snd p),if snd(snd p)<?h2 then(if h2<?W63 then W63-1 else W64-1)else snd(snd p)))] |None=>[]end)a.
Lemma Yji3 {F} a b(s:state 64 F):iok a s ->iok(iwiden a b)s.
Proof.
intros O x lo hi I;unfold iwiden in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|].
pose proof(w2n_lt w)as Lw;change(dimword 64)with 18446744073709551616 in Lw;unfold W64.
destruct(l2<?l1);destruct(N.ltb_spec h1 h2);try destruct(N.ltb_spec h2 W63);unfold W63 in *;lia.
Qed.
Fixpoint ifix(f:ienv->ienv)(n:nat)(J:ienv):option ienv:=match n with O=>None
|S n=>if isub(f J)J then Some J else ifix f n(iwiden J(f J))end.
Lemma Yac7 {F} f n J0 J:ifix f n J0=Some J ->isub(f J)J=true /\forall s:state 64 F,iok J0 s ->iok J s.
Proof.
revert J0;induction n as[|n IH];intros J0 E;cbn in E;[discriminate E|].
destruct(isub(f J0)J0)eqn:Sb;[injection E as <-;split;[exact Sb|auto]|].
destruct(IH _ E)as(C & M);split;[exact C|intros s O;apply M,Yji3,O].
Qed.
Lemma YaV8 f n J:isub(f J)J=true ->ifix f(S n)J=Some J.
Proof. intro C;cbn;rewrite C;reflexivity. Qed.
Section PostDef.
Variable rl:list(varname*varname).
Fixpoint post(p:prog 64)(ie:ienv){struct p}:ienv:=match p with
| Assign Local x e=>iassign ie rl x e
| Seq a b=>ijoin(post a ie)(post b(post a ie))
| Dec y _ e b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(iassign ie rl y e))
| If _ a b=>ijoin(post a ie)(post b ie)
| While g b=>match ifix(fun J0=>post b(refT rl g J0))8 ie with Some J1=>J1 |None=>ikeep(fun k=>keeps_local k p)ie end
| DecCall y _ _ _ b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(ikill y ie))
| _=>ikeep(fun k=>keeps_local k p)ie end.
Definition rlkeep(p:prog 64):bool:=forallb(fun xy=>keeps_local(fst xy)p && keeps_local(snd xy)p && nobind(fst xy)p && nobind(snd xy)p)rl.
End PostDef.
Lemma YkSI rl a b:rlkeep rl(Seq a b)=true ->rlkeep rl a=true /\rlkeep rl b=true.
Proof.
unfold rlkeep;rewrite !forallb_forall;intro H;split;intros xy I;pose proof(H xy I)as P;cbn[keeps_local nobind]in P;
repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
Qed.
Lemma Ye2z {F} rl p(s t:state 64 F)r:rlkeep rl p=true ->rok rl s ->evaluate(p,s)=(r,t) ->Y54 r ->rok rl t.
Proof.
intros K R E N x y wx wy I Lx Ly;unfold rlkeep in K;rewrite forallb_forall in K;pose proof(K(x,y)I)as P;cbn[fst snd]in P.
repeat rewrite andb_true_iff in P;destruct P as(((Kx & Ky) & _) & _).
rewrite(YeV x(p,s)Kx r t E N)in Lx;rewrite(YeV y(p,s)Ky r t E N)in Ly;exact(R x y wx wy I Lx Ly).
Qed.
Lemma Yec7 {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->Y54 r ->
exists val u last,child_run(DecCall k sh f args q)s q(set_var k val(set_locals(locals s)u)) /\
evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as <- <-.
exists v,z,last;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|reflexivity]].
Qed.
Theorem YakG {F} rl(x:prog 64*state 64 F):forall ie r t,rlkeep rl(fst x)=true ->iok ie(snd x) ->rok rl(snd x) ->
evaluate x=(r,t) ->Y54 r ->iok(post rl(fst x)ie)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ie r t K O R E N.
assert(Desc:forall q u,child_run p st q u ->forall ie' rr v,rlkeep rl q=true ->iok ie' u ->rok rl u ->evaluate(q,u)=(rr,v) ->Y54 rr ->iok(post rl q ie')v).
{ intros q u Step ie' rr v Kq Oq Rq Ev Nv;exact(IH(q,u)(YLd _ _ _ _ Step)ie' rr v Kq Oq Rq Ev Nv). }
assert(Dflt:iok(ikeep(fun k=>keeps_local k p)ie)t).
{ apply(Yji2 _ ie st t O);intros k Kk;exact(YeV k(p,st)Kk r t E N). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
try exact Dflt.
-   cbn[post].
pose proof E as E0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(iassign ie rl x e)(set_var x val st)).
{ unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
- destruct(Y7c ie rl st O R e lo hi val A V)as(w & -> & Bw);exact(YaWm x(lo,hi)ie st w O Bw).
- apply(Y1g x ie st _ O);intros k Nk;apply Ysw;intro Q;exact(Nk(eq_sym Q)). }
assert(Ri:rok rl(set_var x val st)).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite Ysw in La by(intro Q;exact(Na(eq_sym Q)));rewrite Ysw in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ _ Kp Oi Ri B N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L,FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
-   destruct vk;[|exact Dflt];cbn[post].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
+ destruct(Y7c ie rl st O R e lo hi v A V)as(w & -> & Bw);exact(YaWm x(lo,hi)ie st w O Bw).
+ apply(Y1g x ie st _ O);intros k Nk;apply Ysw;intro Q;exact(Nk(eq_sym Q)).
-   cbn[post];destruct(YkSI rl p1 p2 K)as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;apply Ygc3;exact(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L N).
+ apply Ygc4.
pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L(or_introl eq_refl))as O1.
exact(Desc _ _(seq_right_run _ _ _ _ L)_ _ _ K2 O1(Ye2z rl p1 st u None K1 R L(or_introl eq_refl))E N).
-   cbn[post].
assert(K12:rlkeep rl p1=true /\rlkeep rl p2=true).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K;split;rewrite forallb_forall;intros xy I;pose proof(K xy I)as P;
cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _).
+ apply Ygc3;exact(Desc _ _ Step _ _ _(proj1 K12)O R E N).
+ apply Ygc4;exact(Desc _ _ Step _ _ _(proj2 K12)O R E N).
-   cbn[post].
destruct(ifix(fun J0=>post rl p(refT rl e J0))8 ie)as[J|]eqn:Fx;[|exact Dflt].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono);pose proof(Mono st O)as OJ.
assert(Kb:rlkeep rl p=true)by(unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;exact P).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact OJ].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
assert(Or:iok(refT rl e J)(dec_clock st))by exact(refT_ok rl e J st w OJ R G Nz).
assert(Rd:rok rl(dec_clock st))by exact R.
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
assert(BodyOk:forall rr,o=rr ->Y54 rr ->iok J u).
{ intros rr -> Nr;exact(Ya5w _ _ u Cl(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ _ Kb Or Rd B Nr)). }
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(BodyOk _ eq_refl(or_intror(or_introl eq_refl)))].
pose proof(BodyOk _ eq_refl(or_intror(or_intror eq_refl)))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))J _ _ K Ou
(Ye2z rl p(dec_clock st)u _ Kb Rd B(or_intror(or_intror eq_refl)))E N)as Fin.
cbn[post]in Fin;rewrite(YaV8 _ 7 J Cl)in Fin;exact Fin.
+ pose proof(BodyOk _ eq_refl(or_introl eq_refl))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))J _ _ K Ou
(Ye2z rl p(dec_clock st)u _ Kb Rd B(or_introl eq_refl))E N)as Fin.
cbn[post]in Fin;rewrite(YaV8 _ 7 J Cl)in Fin;exact Fin.
-   cbn[post].
destruct(Yec7 _ _ _ _ _ _ _ _ E N)as(val & u & last & Child & Ev & ->).
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(ikill x ie)(set_var x val(set_locals(locals st)u))).
{ apply(Y1g x ie st _ O);intros k Nk;rewrite Ysw by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
assert(Ri:rok rl(set_var x val(set_locals(locals st)u))).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite Ysw in La by(intro Q;exact(Na(eq_sym Q)));rewrite Ysw in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _ Child _ _ _ Kp Oi Ri Ev N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L;cbn[res_var];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
Qed.
 
Definition vsz(se:senv)(e:exp 64):option N:=match e with
| RField _(Var Local x)=>match sget se x with Some(Comb shs)=>if forallb(fun sh=>match sh with One=>true |_=>false end)shs then Some 1 else None |_=>None end
| _=>vsize se e end.
Lemma Ydeg {F} se(s:state 64 F)e vv n:sok se s ->eval s e=Some vv ->vsz se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[ | |es|i e1| | | | | | | | | | | |];try exact(Yaik se s _ vv n So E V).
cbn[vsz]in V;destruct e1 as[ |vk x| | | | | | | | | | | | | |];try discriminate V;destruct vk;try discriminate V.
destruct(sget se x)as[[| shs|nm]|]eqn:G;try discriminate V;destruct(forallb _ shs)eqn:A;[injection V as <-|discriminate V].
destruct(So x _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E.
destruct w as[wv|vs|nm fs];cbn in Sw;try discriminate Sw;injection Sw as Sw.
destruct(i<?LENGTH vs)eqn:Li;[injection E as <-|discriminate E];apply N.ltb_lt in Li.
assert(Iv:In(EL i vs)vs).
{ assert(LL:forall l:list(panSem.v 64),LENGTH l=N.of_nat(length l))by(clear;induction l as[|a r IH];cbn[LENGTH length];[reflexivity|rewrite IH;lia]).
rewrite EL_nth by exact Li;apply nth_In;rewrite LL in Li;lia. }
rewrite forallb_forall in A;pose proof(A(shape_of(EL i vs)))as P.
rewrite <-Sw in P;specialize(P(in_map _ _ _ Iv)).
destruct(EL i vs)as[wv| |];cbn in P;try discriminate P;reflexivity.
Qed.
Section Track.
Variable rl:list(varname*varname).
Variable stat:renv.
Definition ipat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Local b;Panop Mul[E;Const k]]=>Some(b,E,k) |_=>None end.
Lemma Ygc5 e b E k:ipat2 e=Some(b,E,k) ->e=Op asm.Add[Var Local b;Panop Mul[E;Const k]].
Proof. unfold ipat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
Definition gpat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(g,E,k) |_=>None end.
Lemma Yf3V e g E k:gpat2 e=Some(g,E,k) ->e=Op asm.Add[Var Global g;Panop Mul[E;Const k]].
Proof. unfold gpat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
 
Definition iptr(env:renv)(ie:ienv)(e:exp 64)(n:N):bool:=match ipat2 e with
| Some(b,E,k)=>match aev ie rl E with Some(_,h)=>cmem b(h*w2n k+n)env |None=>ptr_ok env e n end
| None=>match gpat2 e with
| Some(g,E,k)=>match aev ie rl E,aget stat g with Some(_,h),Some r=>(h*w2n k+n<=?r) |_,_=>ptr_ok env e n end
| None=>ptr_ok env e n end end.
Lemma YcpZ {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->rok rl s ->iptr env ie e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(Yc2R H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yc2R H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(Yc2R H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(Yf3V e g E0 k Gp)as ->.
destruct(YHu _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(YaFj _ _ _ Ag)Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yc2R H env s _ n a Hd O P E)].
pose proof(Ygc5 e b E0 k Ip)as ->.
destruct(Ya22 _ _ _ P)as(r & Ir & Le).
destruct(YHu _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia.
Qed.
Fixpoint itrk(se:senv)(env:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>rlkeep rl a && itrk se env ie a && itrk se(ck(fun k=>keeps_local k a)env)(post rl a ie)b
| If g a b=>itrk se env(refT rl g ie)a && itrk se env(refF g ie)b
| While g b=>rlkeep rl b && match ifix(fun J0=>post rl b(refT rl g J0))8 ie with
| Some J=>itrk se(ck(fun k=>keeps_local k b)env)(refT rl g J)b |None=>false end
| Dec y sh e b=>itrk((y,sh)::se)(decenv stat y e env)(iassign ie rl y e)b
| DecCall y sh _ _ b=>itrk((y,sh)::se)(ck(neqv y)env)(ikill y ie)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>itrk(srem key se)(ck(neqv key)env)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsz se dv with Some n=>iptr env ie de(8*n) |None=>false end end
| StoreByte de _=>iptr env ie de 1
| _=>true end.
Section TA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis Hd:H<dimword 64.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis RK:forall p(s:state 64 F),lreach b e p s ->rok rl s.
Lemma Yco8(s:state 64 F)x e0 val ie:iok ie s ->rok rl s ->eval s e0=Some val ->iok(iassign ie rl x e0)(set_var x val s).
Proof.
intros O R V;unfold iassign;destruct(aev ie rl e0)as[[lo hi]|]eqn:A.
- destruct(Y7c ie rl s O R e0 lo hi val A V)as(w & -> & Bw);exact(YaWm x(lo,hi)ie s w O Bw).
- apply(Y1g x ie s _ O);intros k Nk;apply Ysw;intro Q;exact(Nk(eq_sym Q)).
Qed.
Lemma YjjV se env ie p(s:state 64 F)q u:lreach b e p s ->itrk se env ie p=true ->okH H env s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(RK _ _ At)as R.
destruct L;cbn[itrk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(iassign ie rl x e0);split;[exact A|split;[|split]].
+ exact(YdqL(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(Yco8 s x e0 val ie Oi R H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,ie;split;[tauto|split;[|split];assumption].
- destruct A as((Ka & _) & Ab);exists se,(ck(fun k=>keeps_local k p)env),(post rl p ie);split;[exact Ab|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(YakG rl(p,s)ie None u Ka Oi R H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,(refT rl g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_true_iff in Z;exact(refT_ok rl g ie s w Oi R H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,(refF g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Oi H0).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(refT rl g J);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ lazymatch goal with G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))end.
+ intros x sh G;exact(So x sh G).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),J;split;[cbn[itrk];rewrite Kb,(YaV8 _ 7 J Cl),YaM1;exact A|split;[|split]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG rl(p,dec_clock s)(refT rl g J)r u Kb _ R Ev NE));exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Oi);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- exists((key,sh)::se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Oi);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exact(YDD se _ key sh val So' H2).
Qed.
Theorem YjjU se env ie q(u:state 64 F):itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ie;auto|].
destruct IH as(se' & env' & ie' & A' & O' & Oi' & S');exact(YjjV se' env' ie' p s q u R A' O' Oi' S' L).
Qed.
Theorem YeCq se env ie de dv(s:state 64 F)dst v:itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->
lreach b e(panLang.Store de dv)s ->Yi5 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A O Oi So R K D V;destruct(YjjU se env ie _ s A O Oi So R)as(se' & env' & ie' & A' & O' & Oi' & S').
cbn[itrk]in A';rewrite K in A';destruct(vsz se' dv)as[n|]eqn:Vs;[|discriminate A'].
rewrite(Ydeg se' s dv v n S' V Vs);exact(YcpZ H env' ie' s de(8*n)dst Hd O'(HG _ _ R)Oi'(RK _ _ R)A' D).
Qed.
End TA.
End Track.
End Qr5.

Module QHh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YXp:=Yh guestFn_divmnu.
Definition dv_ps:=params(strlit "divmnu").
Definition dv_rl:=[(strlit "m",strlit "n")].
Definition dv_env:renv:=[(strlit "q",128);(strlit "r",64)].
Definition dv_ie:ienv:=[(strlit "m",(1,16));(strlit "n",(1,8))].
Example dv_checked:itrk dv_rl statT dv_ps dv_env dv_ie YXp=true /\
(keeps_local(strlit "m")YXp && nobind(strlit "m")YXp && keeps_local(strlit "n")YXp && nobind(strlit "n")YXp)=true /\
root_keeps YXp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YixX {F}(e s:state 64 F)H de dv dst v:code e=Yi ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
lreach YXp e(panLang.Store de dv)s ->Yi5 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So G Rs K D V.
destruct dv_checked as(A & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm) & Kn) & Nn).
assert(HG:forall p(x:state 64 F),lreach YXp e p x ->okG H statT x).
{ intros p x Rx;exact(okG_reached H YXp e C Rk G p x(Yac _ _ _ _ Rx)). }
assert(RK:forall p(x:state 64 F),lreach YXp e p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(YiQ _ _ e p x(proj2(andb_true_iff _ _)(conj Km Nm))Rx)in La.
rewrite(YiQ _ _ e p x(proj2(andb_true_iff _ _)(conj Kn Nn))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
exact(YeCq dv_rl statT H YXp e Hd HG RK dv_ps dv_env dv_ie de dv s dst v A O Oi So Rs K D V).
Qed.
End QHh.

Module Qcr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint subs(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>subs b
| Seq a b|If _ a b=>subs a++subs b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>subs h
| _=>[]end.
Lemma YblB p:In p(subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma YdbK:forall p q r,In q(subs p) ->In r(subs q) ->In r(subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma lchild_sub {F} p(s:state 64 F)q u:lchild p s q u ->In q(subs p).
Proof.
destruct 1;cbn[subs];try(right;apply YblB);try(right;apply in_app_iff;left;apply YblB);try(right;apply in_app_iff;right;apply YblB).
- destruct(negb _);right;apply in_app_iff;[left|right];apply YblB.
- left;reflexivity.
Qed.
Lemma lreach_sub {F} root(e:state 64 F)q u:lreach root e q u ->In q(subs root).
Proof. induction 1 as[|p s q u R IH L];[apply YblB|exact(YdbK _ _ _ IH(lchild_sub _ _ _ _ L))]. Qed.
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[]end
| _=>[]end.
Lemma YI6:forall p q f args,In q(subs p) ->YJ q f args ->In f(callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[subs]in Iq;cbn[callees];destruct Iq as[<-|Iq];
try(cbn[YJ]in Here;try contradiction;destruct Here as[-> _];left;reflexivity);
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition bodyof(f:funname):prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Lemma entry_body {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->b=bodyof f.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold bodyof.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Section Closure.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:list funname).
Hypothesis Cs:code start=Yi.
Hypothesis Croot:forall f,In f(callees root) ->In f C.
Hypothesis Cclosed:forall g f,In g C ->In f(callees(bodyof g)) ->In f C.
Theorem YaDn q(u:state 64 F):reached root start q u ->lreach root start q u \/exists g,In g C /\In q(subs(bodyof g)).
Proof.
induction 1 as[|p s q u R IH Step];[left;apply lr0|].
pose proof(YN _ _ Cs _ _ R)as Cp.
destruct(YaGf p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
- destruct IH as[A|(g & Ig & Iq)];[left;exact(lrs _ _ _ _ _ _ A L)|right;exists g;split;[exact Ig|exact(YdbK _ _ _ Iq(lchild_sub _ _ _ _ L))]].
- right;exists f;rewrite(entry_body s f args q ls rt Cp En);split;[|apply YblB].
destruct IH as[A|(g & Ig & Ip)].
+ exact(Croot f(YI6 _ _ f args(lreach_sub _ _ _ _ A)Here)).
+ exact(Cclosed g f Ig(YI6 _ _ f args Ip Here)).
Qed.
End Closure.
Definition nostore(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
 
Definition dvC:=[strlit "nlz32";strlit "div64by32"].
Example dvC_ok:forallb(fun f=>memb f dvC)(callees YXp)=true /\
forallb(fun g=>forallb(fun f=>memb f dvC)(callees(bodyof g)))dvC=true /\
forallb(fun g=>forallb nostore(subs(bodyof g)))dvC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YfRF {G}(e s:state 64 G)H de dv dst v:code e=Yi ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
reached YXp e(panLang.Store de dv)s ->Yi5 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So Gk Rs K D V.
destruct dvC_ok as(A1 & A2 & A3).
destruct(YaDn YXp e dvC C
(fun f I=>YqT f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>YqT f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))_ _ Rs)as[L|(g & Ig & Iq)].
- exact(YixX e s H de dv dst v C Hd O Oi R So Gk L K D V).
- exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
Qed.
End Qcr.

Module Qa8a.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa6D QaJG QaBh QaIh Qak5 QaLE Qjs QlP QL0 QwB QbY Qaw Qad QaGR QnY QaC Qn6 QaHh Qe5 Qfx Qayf QaF2.
Import Parameters.
Import QbqR QbaB QbaD QbyN QaJG Qa6C QaS0 QaLE QaIh QaBh QL0 Qak5 QlP Qe5 Qaw Qmf QaA0 QwB QbY QaGR QaTE Qpm Qn6 QaM Qfx.
Import alignment.
Import QaS0 QaLE QaJ7 QaCx.
Import QaF2.
Import QaSo QoS.
Import QbyM QbaA QbvZ QaJG Qaw Qbtz QhP.
Import QaSZ QbqQ QaS QiB.
Import QbaC QaIh QaGR Qfx.
Import QbyL Qbay Qbaz QaU3 QyT QaNO Qm1 Qa2 ProtectedGlobal.
Import QaU4 QaLD.
Import QaAe Qfh Qakw Qat6 QzW QYC QWH QO8 QOc Qxy QTn Qjd.
Import Qex Qmf QbaF Qa75 Qn6 QlP Qe5.
Import QbaE Qdz Qh2.
Import Qbs.
Import QaTE QaC QSh.
Import Qa74 Qjs QaA0 QaM Qm2 Qtq Qnk QaL QaHh QiQ.
Import Qa2Q QaBh QaU2 Qa9l Qak5 QnY QL0 QwB Qad QbY Qaqg.
Import QcB.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbz QbB QEX QEf QzW Qae.
Import QaY QqR Qbd Qil QF1 QAW QF0.
Import QGo QCF Qol QoF Qdf QhB.
Import QHf QaN Qao.
Import QEl Qpi QDv QiC.
Import QHu QHB QHA QbY QaL Qff Qee Qtq QZ QCa.
Import Qkd Qka QHt QHz Qnk QH8 Qj1 Qaw Qfx QaC QaP QGW QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.
Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.

Import QaEr QawD Qm2 QaGR.
Import QlM QlP Qayf.
Import QaSZ QaUr QaRH Qav.
Import QaU2 QaU3 QaJ7 QaCx QL0 QO8.
Import QaU4 Qakw Qfh QaAe QwB QaL QnY QaLD QbY Qaqg Qad.
Import panSem.
Import asm.
Import Qa0U Qa74 Qou Qbs QbL.
Import Qak5 QnY QaCx QaF1 QL0 Qad Qaw QbY Qm2 Qpt QaCZ QyT.
Import QboQ Qa6D Qa6C QaS0 QbaA QbaB QbaC QbaD Qa9l Qbay QaSo QaLE QaTE QbaE QbaF Qa75 QaIh QaSZ QaU2 QaUr Qa2Q Qbaz QbyW QaBh QbCx Qay1 QaDh.
Import Qfh QwB QaL Qtq.
Import QT Qak Qgn Qea Qbd QgP QmG QaF QaJ.
Import QgV Qae Qat QN Qa7 Qd0.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import QapR.
Import QazB Qazf Qaze.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx QaHh QiC Qa1F Qayf QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI Qa2H.
Import Qpt QaCZ Qbht Qa7U QaTz.
Import QaUi QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Import QLd QQ6.
Import Qm2.
Import QiQ QaX Qfk QaB.
Import QaAe QaLD.
Import Qakw Qfh QwB QaL QnY Qa9f QaUr Qa70 Qee QbY Qaqg Qad QO8.
Import Base.
Import Qou QcJ QaU Qa0T.
Import QaAe QaNO Qat6 QaU4 QaU3.
Import QbqZ QaIi Qbjm QaVQ Qakw QbI2 QbNf QauW QAb.
Import QbI7 QsL QpH QbNh QJ6 QWw.
Import QbRT QbMJ Qbho QhD QaEQ.
Import QaK1 Qbfx QaK0 Qa7 Qaon QaFw QbqD QaBv QaEo Qak Quu QbCk QaF QaJ.
Import QbWy QbWz QbRX QbbS QbhD QaZK QN Qc2 Qac QSS Qav.
Import QbRY QbFT QbRZ QaGp Qat.
Import QbhE QaBQ Qa2F QaP Qbd QaUZ QbN.
Import Qaix QcE QaHN Q8D Q51 Qfx QbaJ Qa32 Qex QaY QaC QiZ QaFN QaX.
Import QbqE QbWw QaDd QaL Qaa0 Qm2 Qtq QaGS QbmW Qfh.
Import QbRV Qmd QbI9 QbRU QaMJ Qbjp QbhC QaML Qaw Qae QT QU QQ QwB Qah QbWB.

Import QaAf QbNi Qnk QaDh QaS Qad QZ.
Import QbWx QbRW QbNj QbyP QbFU QbNk QbI8 Qay1 Qb15 QaU5 QatJ QzX.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi.
Local Example leaf_item_binding:
YaO3=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(Yb1N(strlit "arr")1)Ycfi.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:
FLOOKUP Yi(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

 
Theorem YimP {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->YuW s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(YaO3,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YbFj s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(Yc6p s parsed(strlit "arr")arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QsL.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YXO _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold Ycfi in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path /\Ya make(strlit "nlen")path_len /\
Ya make(strlit "vptr")ptr /\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(YdhO make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)
as(_ & Ptr & Len).
pose proof(YcV1 make made hp path path_len ptr len result C
(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YBo(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Yado make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p /\Ya leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(YcM _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(YcM _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbE leaf_entry u _(Var Local(strlit "p"))_ _(Ybc leaf_entry _ _(n2w 8)Leaf)Pval First)as(_ & _ & Keep1).
destruct(YbE u v _(Var Local(strlit "n"))_ _(Ybc u _ _(n2w 16)Lf)Nf Second)as(_ & Stored2 & Keep2).
pose proof(f_equal(@memory _ _) (YaDL _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
Qed.
Definition YRK {F}(s:state 64 F)(live:word 64->Prop)kinds:=
holds(Yary live)(memory s) /\YbBd s live kinds.
 
Lemma YbXm {F}(s t:state 64 F)hp live kinds:YjG(w2n hp)live kinds ->YRK s live kinds ->
YTx s t hp ->YRK t live kinds.
Proof.
intros Blocks(Cache & Edges)Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yde(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
split.
- apply(holds_local(Yary live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(Yoo(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Field by(first[exact I|rewrite K;cbn[Yde];lia]);exact E.
+ intros i B;unfold YmR,slot_address;rewrite Field by(first[exact I|rewrite K;cbn[Yde];lia]);exact(E i B).
Qed.
 
Lemma YdqS {F}(s:state 64 F)live kinds base k:YRK s live kinds ->~live base ->
aligned 3 base ->ordinaryDomain(base+n2w 16)%w ->w2n(theWord(memory s(base+n2w 16)%w))<=heapEnd ->
match k with hashed_block=>True|extension_block=>theWord(memory s(base+n2w 48)%w)<>base
|branch_block=>forall i,i<16 ->YmR(memory s)base i<>base|leaf_block=>True end ->
YRK s(fun n=>live n \/n=base)(Yg6 kinds base k).
Proof.
intros(Cache & Edges)Fresh Al Dom Len Own;split.
- intros n[I| ->];[exact(Cache n I)|exact(conj Al(conj Dom Len))].
- intros n[I| ->].
+ unfold Yg6;destruct(decide(n=base))as[->|_];[contradiction|exact(Edges n I)].
+ unfold Yg6;destruct(decide(base=base))as[_|N];[exact Own|contradiction].
Qed.
Lemma fresh_cache_domain(base:word 64):sourceBase<=w2n base ->w2n base+32<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w.
Proof.
intros Low High Al;assert(P:w2n(base+n2w 16)%w=w2n base+16)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y5E;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+16)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al;reflexivity.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->YjG hp live kinds ->YjG upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:
YjG(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\Yg6 kinds base kind node=kinds node.
Proof.
intros(Fit & _)Grow n In;split;[left;exact In|].
unfold Yg6;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Yde]in Fit;lia.
Qed.
End Qa8a.

Module QaAy.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qtq QZ QaS QCa Qdj.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.

Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.

Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V.

Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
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

Import alignment.
Import finite_map alist.
Import panSem.
Import asm.

Import Base.
Import alignment.
Import Qbec QQ6 QzX QaIi Qa8a Qm2 Qtq Qakw Qfh QaAe Qat6 QyT Qff Qad QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition node_cells(kinds:word 64->trie_block_kind)(live:word 64->Prop)(a:word 64):Prop:=exists n,live n /\w2n n<=w2n a /\w2n a+8<=w2n n+Yde(kinds n).
Definition Yizh(m:YxR)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(m(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->YmR m n i<>n|leaf_block=>True end.
Definition YbYa(hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(Yli kinds live)m /\holds(YbqA hp kinds live)m /\
holds(Yary live)m /\Yizh m kinds live /\(forall n,live n ->w2n n+Yde(kinds n)<=w2n hp)|}.
intros m m' Same(G & V & C & E & B).
assert(Field:forall n o,live n ->o+8<=Yde(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
split;[|split;[|split;[|split;[|exact B]]]].
- apply(holds_local _ m m');[|exact G];intros a(n & In & Edge).
pose proof(B n In);pose proof(w2n_lt hp);destruct(Yat3(kinds n)n a ltac:(lia)Edge);apply Same;exists n;split;[exact In|lia].
- apply(holds_local _ m m');[|exact V];intros a Cell;destruct(Yay7 _ _ _ Cell)as(n & off & In & -> & Fit & _);exact(Field n off In Fit).
- apply(holds_local _ m m');[|exact C];intros a(n & In & ->);apply Field;[exact In|pose proof(Yoo(kinds n));lia].
- intros n In;pose proof(E n In)as En;destruct(kinds n)eqn:K;try exact En.
+ rewrite Field by(first[exact In|rewrite K;cbn[Yde];lia]);exact En.
+ intros i I;unfold YmR,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[Yde];lia]);exact(En i I).
Defined.

Lemma Yep0 {F}(s:state 64 F)hp live kinds:YJa s hp live kinds <->
Yo s hp /\YjG(w2n hp)live kinds /\(forall n,live n ->w2n YF+16<=w2n n) /\holds(YbYa hp kinds live)(memory s).
Proof.
split.
- intros(H & B & G & Fl & V & C & E);split;[exact H|split;[exact B|split;[exact Fl|]]].
exact(conj G(conj V(conj C(conj E(proj1 B))))).
- intros(H & B & Fl & G & V & C & E & _);exact(conj H(conj B(conj G(conj Fl(conj V(conj C E)))))).
Qed.
 
Lemma YdsX hp kinds live out:YjG(w2n hp)live kinds ->(forall n,live n ->Ygm out<=w2n n) ->
owned_below(YbYa hp kinds live)hp /\YxZ(YbYa hp kinds live)Yc3 Yc2 out.
Proof.
intros(Fit & _)Above.
assert(Range:forall a,cells(YbYa hp kinds live)a ->Ygm out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & L & U);specialize(Fit n In);specialize(Above n In);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YbBv;intros a R;exact(proj1(Range a R))].
Qed.
 
Definition YiZL(m:YxR)(h:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=
forall n off,live n ->YRi(kinds n)=Some off ->
(n2w 0<+theWord(m(n+n2w(off+8))%w))%w=true ->
YbAL(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))<=w2n h \/w2n h+16<=w2n(byte_align(theWord(m(n+n2w off)%w))).
Definition YLU(h hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(YbYa hp kinds live)m /\YiZL m h kinds live|}.
intros m m' Same(D & A);split;[exact(holds_local(YbYa hp kinds live)m m' Same D)|].
destruct D as(_ & _ & _ & _ & B).
assert(Field:forall n o,live n ->o+8<=Yde(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply Yq;lia).
rewrite P;lia. }
intros n off In Key;assert(Fit:off+16<=Yde(kinds n))by(destruct(kinds n);cbn[YRi Yde]in Key|-*;try discriminate;injection Key as <-;lia).
rewrite !Field by(first[exact In|lia]);exact(A n off In Key).
Defined.
Lemma Yd5O h hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YLU h hp kinds live)m ->holds(YLU h hp' kinds live)m.
Proof.
intros G((Gr & V & C & E & B) & A);split;[|exact A].
split;[exact Gr|split;[exact(Yep1 hp hp' kinds live m G V)|split;[exact C|split;[exact E|intros n In;pose proof(B n In);lia]]]].
Qed.




 


 
Definition YlQn {F}(s:state 64 F)h root:=exists hp out sec live kinds,
Yo s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\(forall n,live n ->Ygm out<=w2n n) /\
(forall n,live n ->w2n n+Yde(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
YjG(w2n hp)live kinds /\(forall n,live n ->w2n YF+16<=w2n n) /\
holds(YLU h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=Word sec /\Ygq live root.






 
End QaAy.

Module Qayl.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qtq QZ QaS QCa Qdj.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.

Import QWw QW7 QWW QRd QWG Qat.
Import Qaa0.
Import Qa2 QpS.

Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V.

Import Qafr Q9M QaX QaB QaM QQ6 QaEq Qav Qam.
Import QbfB.
Import QUO Qbec Q28 Qat6 QwB.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qbec QQ6 QzX QaIi Qm2 Qtq Qakw Qfh QaAe Qat6 QyT Qff Qad QaL.
Import QaAy QbyF QcA Qdw Qa8a QAb Qat QbNh Qbl.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YdwZ(base:word 64)o:sourceBase<=w2n base ->o mod 8=0 ->w2n base+o+8<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w o)%w.
Proof.
intros Low Om High Al;assert(P:w2n(base+n2w o)%w=w2n base+o)by(apply Yq;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply Y5E;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al,Om;reflexivity.
Qed.
 
Definition Yy0(hp h:word 64)kinds(live:word 64->Prop)(ptr len:word 64):Prop:=
YdsZ hp kinds live ptr len /\((n2w 0<+len)%w=true ->YbAL ptr len<=w2n h \/w2n h+16<=w2n(byte_align ptr)).
 


 
End Qayl.

Module QapC.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaZ Qbz QbB QEX QEf QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY QaP QqR Qbd QaC Qil QQ Qe5 QqI QF1 QqK QAW QF0 Qak.
Import lemmas.
Import QGo Qib QCF Qol QoF Qdf Qj1 Qka Qkd QhB.
Import Parameters.
Import QHf Qj1 Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qka Qkd Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qnk Qtq QZ QaS QCa Qdj.
Import Parameters.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
Import QIi QEP Qe5 QH7 QHZ QDd QAJ QEe QiQ QaF QEp Qfe.

Import QKn QJ2 QKf QqI QqK QqX QaZ Qxy Qib.
Import QKq QaJ.
Import Qch Qax QaU Qay QbD QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa Qpk.
Import QK5 QrG Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QLd QQ6.
Import QWw QW7 QWW QRd QWG Qat.
Import Qa2 QpS.
Import QUO QbfB QwB Qat6.
Import Qbec.
Import QOc QbyH QaaK.
Import alignment.
Import QWH QO8 QYC QEf.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y6S h root sec)(memory s) /\YjG(w2n hp)live kinds /\holds(Yli kinds live)(memory s) /\Ygq live root /\YuQ s(w2n hp)live kinds /\YvC s(w2n h+16)live kinds.
Import QaAy Qayl QzX QO8 QWH QbyH QaaK QEf QzW Qad.
 
Definition YlP {F}(s:state 64 F)(h hp out root sec:word 64)live kinds:=
Yo s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
Ygm out<=w2n h /\(forall n,live n ->Ygm out<=w2n n) /\
(forall n,live n ->w2n n+Yde(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
YjG(w2n hp)live kinds /\(forall n,live n ->w2n YF+16<=w2n n) /\
holds(YLU h hp kinds live)(memory s) /\holds(Y6S h root sec)(memory s) /\Ygq live root /\
YuQ s(w2n hp)live kinds /\YvC s(Ygm out)live kinds.
Definition YhqZ {F}(s:state 64 F)(h:word 64):=exists hp out root sec live kinds,YlP s h hp out root sec live kinds.


 
End QapC.

Module QaPQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Definition Yauk {F}(s:state 64 F)live kinds : footprint:=fun a=>
exists n key len,live n /\YtN(kinds n) /\memory s(n+n2w 32)%w=panSem.Word key /\
memory s(n+n2w 40)%w=panSem.Word len /\YJY key(w2n len)a.

Theorem YbSI {F}(s t:state 64 F)h hp next out root sec live kinds p r writes:
YlP s h hp out root sec live kinds ->Yo t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->Yva writes(memory s)(memory t) ->
Yh8(cells(YLU h hp kinds live))writes ->
Yh8(cells(Y6S h root sec))writes ->
Yh8(Yauk s live kinds)writes ->
YlP t h next out root sec live kinds.
Proof.
intros(Hp & Hash & Size & Low & Above & Apart & Blocks & Floor & Mem & Handle & Child & Paths & Keys)
Next Growth HashSlot Run Changed Nodes Header Slices.
assert(Field:forall n,live n ->YtN(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Changed;intro Hit;refine(Nodes(n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[Yde]in Fit|-*;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Next|split;[now rewrite HashSlot|split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[destruct Blocks as(Fit & Distinct);split;[intros n In;specialize(Fit n In);lia|exact Distinct]|split;[exact Floor|]].
split;[apply(Yd5O h hp next _ _ _ Growth);exact(Y1c _ _ _ _ Changed Nodes Mem)|].
split;[exact(Y1c _ _ _ _ Changed Header Handle)|split;[exact Child|]].
split.
- intros n In Kind;destruct(Paths n In Kind)as(key & len & P & L & Slice & Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Zero|Bytes];[now left|right].
assert(Protected:Yh8(YJY key(w2n len))writes).
{ intros a A Hit;refine(Slices a _ Hit);exists n,key,len;auto. }
destruct(YaN3 s t p r key len _ writes Run Bytes Changed Protected)as(Fit & Nibs);split;[lia|exact Nibs].
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End QaPQ.

Module QaVY.
Import Base.
Import words.
Import panSem.
Import QaPQ QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.

Open Scope N_scope.

Definition YYx {F}(s:state 64 F)h hp root sec live kinds(writes:footprint):=
Yh8(cells(YLU h hp kinds live))writes /\
Yh8(cells(Y6S h root sec))writes /\Yh8(Yauk s live kinds)writes.

Lemma YiSn {F}(s:state 64 F)h hp out root sec live kinds writes:
YlP s h hp out root sec live kinds ->
(forall a,writes a ->w2n hp<=w2n a) ->
YYx s h hp root sec live kinds writes.
Proof.
intros(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _)Fresh.
destruct(YdsX hp kinds live out Blocks Above)as(Nodes & _).
destruct(Yc9e h root sec hp out Room Low)as(Handle & _).
split;[intros a Cell Write;specialize(Nodes a Cell);specialize(Fresh a Write);lia|split].
- intros a Cell Write;specialize(Handle a Cell);specialize(Fresh a Write);lia.
- intros a(n & k & l & In & Pb & K & L & Cell)Write.
destruct(Paths n In Pb)as(key & len & P & Size & Slice & _).
rewrite K in P;injection P as <-;rewrite L in Size;injection Size as <-.
destruct Slice as[->|(Fit & _)].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(YaPE k l(w2n hp)a Fit(w2n_lt hp)Cell);specialize(Fresh a Write);lia.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import Qae QN QT Qaf QU.

Theorem Yczy {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=Yi ->w2n hp<=w2n Yy ->Ya s(strlit "n")bytes ->
YlP s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
let next:=Yaa hp bytes in
ret=ValWord hp /\w2n hp+w2n bytes<=w2n next /\
YlP t h next out root sec live kinds /\
YYx t h next root sec live kinds(fun a=>w2n hp<=w2n a).
Proof.
intros C Lim Narg Graph Run next.
destruct(YdK s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof(proj1 Graph)as Hp;unfold Yo in Hp;rewrite Hp in P;injection P as <-.
specialize(Grow Lim);fold next in Grow,G.
split;[exact Return|split;[exact Grow|split]].
- refine(YbSI s t h hp next out root sec live kinds _ _(fun _=>False)
Graph _ ltac:(lia)_ Run _ _ _ _).
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ intros a _;now rewrite Mem.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
- destruct(YiSn s h hp out root sec live kinds _ Graph(fun a H=>H))as(Nodes & Handle & Slices).
split;[exact Nodes|split;[exact Handle|]].
unfold Yauk in *;now rewrite Mem.
Qed.
End QaVY.

Module Qcg6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words alignment.
Import QbyH QaPQ QaVY Qae.
Lemma Yean {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Ya s(strlit "n")bytes ->
YlP s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
YYx t h(Yaa hp bytes)root sec live kinds(fun a=>w2n hp<w2n a+8).
Proof.
intros C Lim Al Narg Graph Run.
destruct(YdK s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof Graph as(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _).
destruct(YdsX hp kinds live out Blocks Above)as(Nodes & _).
destruct(Yc9e h root sec hp out Room Low)as(Handle & _).
split;[intros a A Bad;specialize(Nodes a A);lia|split].
- intros a A Bad;specialize(Handle a A);lia.
- intros a(n & key & len & In & Kind & K & L & Cell)Bad;rewrite Mem in K,L.
destruct(Paths n In Kind)as(k & l & Pk & Pl & V & _).
rewrite K in Pk;injection Pk as <-;rewrite L in Pl;injection Pl as <-.
destruct V as[->|Slice].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(YeLi key len hp a Al(proj1 Slice)Cell);lia.
Qed.
End Qcg6.

Module QvK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Definition g1W:=map strlit["divmnu";"memzero";"memcpy";"st_be64";"st_be32";"u256_to_be32";"buffer_read";"keccak256";"alloc";"heap_mark";"heap_release";"charge_gas"].
Definition isW1 f:=memb f g1W.
Definition cn(e:exp 64):option N:=option_map(fun w=>w2n w)(cval e).
Definition wreq1(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "memzero")then match args with[d;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "memcpy")then match args with[d;_;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "st_be64")then match args with[d;_]=>Some[(d,8)] |_=>None end
else if bool_decide(f=strlit "st_be32")then match args with[d;_]=>Some[(d,4)] |_=>None end
else if bool_decide(f=strlit "u256_to_be32")then match args with[_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "buffer_read")then match args with[_;_;_;n;d]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "keccak256")then match args with[_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "divmnu")then match args with[q;r;_;_;_;_]=>Some[(q,128);(r,64)] |_=>None end
else if memb f(map strlit["alloc";"heap_mark";"heap_release";"charge_gas"])then Some[]else None.






 






Definition YiUC:=Yh guestFn_pre_bls_g1_add.
Section G1.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached YiUC start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






 


 




 


End G1.
End QvK.

Module QlG.
Import Base Classical.
Import words.
Import finite_map alist.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QvK Qh7 QJ QN QT QdP QU QbD QbU Qzm Qvl Qpl.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydi {F}(s:state 64 F)f args body ls rt
parameters expected expected_rt i key expr:
code s=Yi ->entry_call s f args body ls rt ->
FLOOKUP Yi f=Some(parameters,(expected,expected_rt)) ->
nth_error parameters i=Some(key,One) ->nth_error args i=Some expr ->
exists w,body=expected /\eval s expr=Some(ValWord w) /\
Ya(set_locals ls(dec_clock s))key w.
Proof.
intros Code(vs & Values & Lookup & _)Declaration Param Operand.
unfold lookup_code in Lookup;rewrite Code,Declaration in Lookup.
lazymatch type of Lookup with(if ?check then _ else _)=_ =>
destruct check eqn:Shape in Lookup
end;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(Distinct & Types).
apply ALL_DISTINCT_NoDup_list in Distinct;apply bool_decide_spec in Types.
destruct(mmap_nth(eval s)args vs i expr Values Operand)as(value & At & Read).
pose proof(YaxX _ _ _ _ _ Types Param At)as Kind.
destruct(Ye4 value(eq_sym Kind))as(w & ->).
exists w;split;[reflexivity|split;[exact Read|]].
unfold Ya;cbn[set_locals locals].
assert(Width:length(List.map fst parameters)=length vs)by(rewrite length_map;exact(YNu _ _ Types)).
assert(Name:nth_error(List.map fst parameters)i=Some key)by(rewrite nth_error_map,Param;reflexivity).
rewrite(YaST _ _ _ _ _ Distinct Width Name);exact At.
Qed.

Local Lemma Yeje {F}(s:state 64 F)e k:
cn e=Some k ->eval s e=Some(ValWord(n2w k)).
Proof.
unfold cn;destruct(cval e)as[value|]eqn:Compute;cbn[option_map];[|discriminate].
intro Eq;injection Eq as <-.
rewrite n2w_w2n;exact(YaAA s e value Compute).
Qed.

Local Definition Yh3Y:=[(strlit "dst",One);(strlit "n",One)].
Local Definition Yiag:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example checked_clear_decl:
FLOOKUP Yi(strlit "memzero")=Some(Yh3Y,(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example checked_copy_decl:
FLOOKUP Yi(strlit "memcpy")=Some(Yiag,(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ybo3 {F}(s:state 64 F)args body ls rt H rs:
code s=Yi ->entry_call s(strlit "memzero")args body ls rt ->
wreq1(strlit "memzero")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->YeI body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|size[|unused more]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_clear_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt _
_ _ 1%nat(strlit "n")size Code Enter checked_clear_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(Yeje s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YaW7 _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.

Theorem Ybo2 {F}(s:state 64 F)args body ls rt H rs:
code s=Yi ->entry_call s(strlit "memcpy")args body ls rt ->
wreq1(strlit "memcpy")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->YeI body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|src[|size[|unused more]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_copy_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt _
_ _ 2%nat(strlit "n")size Code Enter checked_copy_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(Yeje s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(YaCp _ base n a Base Count ltac:(lia)ltac:(lia)).
Qed.

Local Definition YhQb:=
[(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)].

Local Example checked_buffer_read_decl:
FLOOKUP Yi(strlit "buffer_read")=
Some(YhQb,(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YbVP {F}(s t:state 64 F)args body ls rt ret H rs:
code s=Yi ->entry_call s(strlit "buffer_read")args body ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros Code Enter Dst Fits Narrow Run.
destruct args as[|buf[|len[|start[|size[|dst[|extra more]]]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;dst]body ls rt
_ _ _ 4%nat(strlit "out")dst Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(length & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;dst]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(offset & _ & _ & Offset).
pose proof(Yeje s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
assert(Width:w2n(n2w n:word 64)=n).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|lia]. }
destruct(YbbY(set_locals ls(dec_clock s))t base(n2w n)length offset ret
Code Base Count Length Offset ltac:(rewrite Width;lia)ltac:(rewrite Width;lia)Run)
as(Globals & Outside).
split;[exact Globals|].
intros a Above;change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;rewrite Width;lia.
Qed.
End QlG.

Module QaZR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Import Ast.
Import QN QT QU Qaf.
Import words.
Import QaVY QaPQ QapC Qbc QMr QtR Qjd QWH.

Definition Y0h base size:footprint:=
fun a=>base<w2n a+8 /\w2n a<base+size.

Theorem YkHj {F}(s t:state 64 F)h hp out root sec live kinds base size dst len p r:
YlP s h hp out root sec live kinds ->
YYx s h hp root sec live kinds(Y0h base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
YdA s t dst len ->evaluate(p,s)=(r,t) ->
YlP t h hp out root sec live kinds /\
YYx t h hp root sec live kinds(Y0h base size).
Proof.
intros Graph(Nodes & Handle & Slices)Lo Hi Gl Words Run.
assert(Write:Yva(Y0h base size)(memory s)(memory t)).
{ intros a Safe;unfold Y0h in Safe;apply Words;lia. }
assert(Head:forall n,live n ->YtN(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In K off O;apply Write;intro W;refine(Nodes _ _ W);exists n;split;[exact In|].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;
cbn[Yde]in Fit|-*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YbSI s t h hp hp out root sec live kinds p r _ Graph _(N.le_refl _)_ Run Write Nodes Handle Slices).
+ unfold Yo;rewrite Gl;exact(proj1 Graph).
+ now rewrite Gl.
- split;[exact Nodes|split;[exact Handle|]].
intros a(n & key & l & In & K & P & L & A)W;refine(Slices a _ W).
rewrite(Head n In K 32(or_introl eq_refl))in P;rewrite(Head n In K 40(or_intror eq_refl))in L.
exists n,key,l;auto.
Qed.
End QaZR.

Module QcD9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QapC QaAy QaL Qo5 QYC QWH QOc QO8 QaIi Qat QwB QZ Qad QzX QyT.
Open Scope N_scope.

Import alignment.
Import SourceSemantics Parameters.
Import Qayl QaVY Qcg6 QaPQ QaZR QAb Qan QnG Qae Qaf QN QT QU.
Import Ast.
Import QyN.

Lemma YfpV {F}(s t:state 64 F)h hp out root sec live kinds bytes val len:
code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Ya s(strlit "n")bytes ->
YlP s h hp out root sec live kinds ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return val),t) ->
w2n len<=w2n bytes ->Yy0(Yaa hp bytes)h kinds live hp len.
Proof.
intros C Lim Al Narg Graph Run Size.
destruct(YdK s t bytes val C Narg Run)as(base & P & Grow & Max & R & Mem & G).
destruct Graph as(Hp & Hash & Room & Low & Above & _ & Blocks & _).
unfold Yo in Hp;rewrite Hp in P;injection P as <-;specialize(Grow Lim).
pose proof(N.le_max_l(w2n YF)(w2n out+40))as Floor;fold(Ygm out)in Floor.
assert(Ba:byte_align hp=hp)by(change(align 3 hp=hp);exact(proj1(bool_decide_spec _)Al)).
split.
- split;[assert(w2n Yy<=heapEnd)by(vm_compute;discriminate);lia|].
intros Pos;pose proof(YgEz _ Pos)as Nonempty;rewrite Ba;split.
+ apply Y5E;[change sourceBase with 2701131776;change(w2n YF)with 2701132496 in Floor;lia|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia|exact Al].
+ split;[lia|split].
* apply Yhmz;[lia|]. assert(A:aligned 3(Yaa hp bytes))by(apply aligned_align);apply aligned_w2n in A;exact A.
* intros n In;right;exact(proj1 Blocks n In).
- intros Pos;right;rewrite Ba;lia.
Qed.
End QcD9.

Module Qdm0.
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
Import QU Qhj Qr5 Qab QbN Qag QN.

Open Scope N_scope.
Local Opaque evaluate.

Definition Yd68:exp 64:=
Cmp Lower(Var Local(strlit "z"))(Const(n2w 32)).

Definition YcGl:prog 64:=
Seq(If(Cmp NotEqual
(LoadByte(Op Add[Var Global(strlit "mpt_hash_scratch");Var Local(strlit "z")]))
(Const(n2w 0)))panLang.Break Skip)
(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)])).

Definition YbBz:=While Yd68 YcGl.

Local Lemma YflG {F}(s t:state 64 F)r:
evaluate(YcGl,s)=(r,t) ->
(r=Some panSem.Break /\ t=s) \/
evaluate(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)]),s)=(r,t) \/
(r=Some Error /\ t=s).
Proof.
unfold YcGl;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)as[[[w]| |]|]end;
try solve[intros[= <- <-];right;right;split;reflexivity].
destruct(negb _).
- rewrite(evaluate_eqn panLang.Break);cbn[evaluate_body];intros[= <- <-];left;split;reflexivity.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];intro Run;right;left;exact Run.
Qed.

Theorem Yht4 {F}(s t:state 64 F)z:
z<=32 ->Ya s(strlit "z")(n2w z) ->
evaluate(YbBz,s)=(None,t) ->
exists last,last<=32 /\Ya t(strlit "z")(n2w last) /\Yx t=Yx s.
Proof.
remember(clock s)as fuel;revert s Heqfuel z.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> z Limit Z Run.
unfold YbBz at 1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yd68)as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exists z;auto].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(lower_true s _ _ w Guard Nz)as(left & right & X & Y & Less).
change(eval s(Var Local(strlit "z"))=Some(ValWord(n2w z)))in Z.
rewrite Z in X;injection X as <-.
change(Some(ValWord(n2w 32))=Some(ValWord right))in Y;injection Y as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;lia).
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(YcGl,dec_clock s))as[r u]eqn:Step in Run.
destruct(YflG _ _ _ Step)as[(-> & ->)|[Assign|(-> & ->)]].
- injection Run as <-;exists z;split;[exact Limit|exact(conj Z eq_refl)].
- destruct r as[res|];[destruct res;try discriminate Run|].
all:try solve[rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign;
destruct(eval _ _)in Assign;try discriminate Assign;destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign].
destruct(YcU _ _ _ _ Assign)as(value & Value & ->).
change(Ya(dec_clock s)(strlit "z")(n2w z))in Z.
cbn[eval OPT_MMAP]in Value;rewrite Z in Value.
change(Some(ValWord((n2w z+(n2w 1+n2w 0))%w))=Some value)in Value.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Value;injection Value as <-.
lazymatch type of Run with evaluate(_,?next)=_=>set(u:=next)in * end.
assert(Hnext:Ya u(strlit "z")(n2w(z+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Time:clock u<clock s)by(unfold u;cbn[set_var set_locals dec_clock set_clock clock];lia).
exact(IH(clock u)Time u eq_refl(z+1)ltac:(lia)Hnext Run).
- discriminate Run.
Qed.

Lemma Yht3 {F}(s t:state 64 F)ret:
evaluate(YbBz,s)<>(Some(panSem.Return ret),t).
Proof.
unfold YbBz.
refine((@YaSJ F(fun _=>False)Yd68 YcGl _)s t ret).
intros src dst value Run.
destruct(YflG _ _ _ Run)as[(Impossible & _)|[Assign|(Impossible & _)]];try discriminate Impossible.
rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign.
destruct(eval _ _)in Assign;try discriminate Assign.
destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign.
Qed.
End Qdm0.

Module QcV5.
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
Import QhF QaB QlG QT QU QaP Qbc QaC QbN QJ Qfk QN QMr.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition loc x:=Var Local(strlit x):exp 64.

Definition YaE9:=Op Add[loc "out";loc "off"].

Definition Ydge key:=Assign Local(strlit "off")(Op Add[loc "off";Var Local key]).

Lemma Yd7u {F}(s:state 64 F)x y(a b:word 64):
Ya s x a ->Ya s y b ->
eval s(Op Add[Var Local x;Var Local y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma YkP1 {F} key f args tail(s t:state 64 F)ret:
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
evaluate(tail,set_var key value(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\
t=YcP s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate].
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
exists b,ls,rt,v,z,last;split;[exists vs;auto|auto].
Qed.

Local Definition YlQO:=[(strlit "dst",One);(strlit "w",One)].
Local Definition Yd0r:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example account_field_code:
FLOOKUP Yi(strlit "rlp_encode_word")=Some(YlQO,(Yh guestFn_rlp_encode_word,One)) /\
FLOOKUP Yi(strlit "rlp_encode_bytes")=Some(Yd0r,(Yh guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;split;reflexivity. Qed.

Definition Yd7i {F}(s:state 64 F)f args(dst:word 64) (width:N):Prop:=
forall body ls rt ret t,entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists n,1<=n<=width /\ret=ValWord(n2w n) /\YML s t(w2n dst)n.

Lemma YhuW {F}(s:state 64 F)dst src:
code s=Yi ->eval s YaE9=Some(ValWord dst) ->
w2n dst+9<=dimword 64 ->
Yd7i s(strlit "rlp_encode_word")[YaE9;src]dst 9.
Proof.
intros Code Destination Fit body ls rt ret t Enter Run.
destruct(Ydi s(strlit "rlp_encode_word")[YaE9;src]
body ls rt _ _ _ 0%nat(strlit "dst")YaE9 Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(Ydi s(strlit "rlp_encode_word")[YaE9;src]
_ ls rt _ _ _ 1%nat(strlit "w")src Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(nonce & _ & _ & Nonce).
exact(YaZw(set_locals ls(dec_clock s))t dst nonce ret Code Out Nonce Fit Run).
Qed.

Lemma Yht7 {F}(s:state 64 F)dst src len maxlen:
code s=Yi ->eval s YaE9=Some(ValWord dst) ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=maxlen) ->
maxlen<=55 ->w2n dst+56<=dimword 64 ->
Yd7i s(strlit "rlp_encode_bytes")[YaE9;src;len]dst(1+maxlen).
Proof.
intros Code Destination Length Max Fit body ls rt ret t Enter Run.
destruct(Ydi s(strlit "rlp_encode_bytes")[YaE9;src;len]
body ls rt _ _ _ 0%nat(strlit "dst")YaE9 Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(Ydi s(strlit "rlp_encode_bytes")[YaE9;src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(count & _ & Count & Size).
pose proof(Length count Count)as Small.
destruct(Ya9A(set_locals ls(dec_clock s))t dst count ret Code Out Size ltac:(lia)Fit Run)
as(n & Width & Value & Globals & Writes).
exists n;split;[lia|exact(conj Value(conj Globals Writes))].
Qed.

Lemma YflV {F}(s t:state 64 F)f args dst out off width key tail ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
key<>strlit "out" ->key<>strlit "off" ->
w2n dst=w2n out+off ->Yd7i s f args dst width ->
evaluate(DecCall key One f args(Seq(Ydge key)tail),s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=width /\code u=Yi /\
Ya u(strlit "out")out /\Ya u(strlit "off")(n2w(off+n)) /\
(forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) /\
YML s u(w2n out) (off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Destination Effect Run.
destruct(YkP1 _ _ _ _ _ _ _ Run)as(body & ls & rt & value & mid & last & Enter & Body & Rest & ->).
destruct(Effect body ls rt value mid Enter Body)as(n & Size & -> & Globals & Writes).
lazymatch type of Rest with evaluate(_,?ready)=_=>set(z:=ready)in * end.
destruct(YaB(Ydge key)tail z last ret eq_refl Rest)as(u & Advance & Tail).
destruct(YcU _ _ _ _ Advance)as(new & Value & ->).
assert(Old:Ya z(strlit "off")(n2w off)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Width:Ya z key(n2w n)).
{ unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
change(eval z(Op Add[Var Local(strlit "off");Var Local key])=Some new)in Value.
rewrite(Yd7u z _ _ _ _ Old Width),word_add_n2w in Value;injection Value as <-.
set(u:=set_var(strlit "off")(ValWord(n2w(off+n)))z)in *.
assert(Keep:forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x).
{ intros x A B;unfold u,z;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);congruence. }
exists u,last,n;split;[exact Size|].
split;[unfold u,z;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Code|].
split;[unfold Ya;rewrite Keep;[exact Out|discriminate|congruence]|].
split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Keep|split;[|exact(conj Tail(conj eq_refl eq_refl))]].
split;[exact Globals|].
intros a Around;change(memory mid a=memory s a);apply Writes;rewrite Destination;lia.
Qed.
End QcV5.

Module Qdm1.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QcV5 QhF QU QZ Qbc QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition loc x:=Var Local(strlit x):exp 64.

Definition YcGp:prog 64:=
Seq(StoreByte(loc "out")(Const(n2w 248)))
(Seq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))
(panLang.Return(loc "off"))).

Definition Ydf8 key src len tail:prog 64:=
DecCall(strlit key)One(strlit "rlp_encode_bytes")[YaE9;src;len]
(Seq(Ydge(strlit key))tail).

Definition YflN:=Ydf8 "wc" (loc "code_hash")(Const(n2w 32))YcGp.
Definition Yfmx:=Ydf8 "wsl" (loc "storage_root")(Const(n2w 32))YflN.
Definition Yd67:=Op Sub[Const(n2w 32);loc "z"].
Definition Yd66:=Ydf8 "wb"
(Op Add[Var Global(strlit "mpt_hash_scratch");loc "z"])Yd67 Yfmx.

Local Lemma YkK9 {F}(s t:state 64 F)out n m:
n<=m ->YML s t out n ->YML s t out m.
Proof. intros Fits(G & W);split;[exact G|intros a Around;apply W;lia]. Qed.

Local Lemma Yeim {F}(s u last t:state 64 F)out used:
used<=110 ->YML s u out used ->YML u last out 110 ->
globals t=globals last ->memory t=memory last ->YML s t out 110.
Proof.
intros Fits W Tail Globals Memory.
destruct(Yais _ _ _ _ _(YkK9 s u _ _ _ Fits W)Tail)as(G & M).
split;[congruence|intros a Around;rewrite Memory;exact(M a Around)].
Qed.

Local Lemma YhuA {F}(s t:state 64 F)out ret:
Ya s(strlit "out")out ->w2n out+110<=dimword 64 ->
evaluate(YcGp,s)=(Some(panSem.Return ret),t) ->
YML s t(w2n out)110.
Proof.
unfold YcGp;intros Out Fit Run.
refine(Ychd s t(strlit "out")0 out _ _ _ ret(w2n out)110 eq_refl Out
ltac:(lia)ltac:(lia)_ Run).
intros u U Tail.
refine(Ychd u t(strlit "out")1 out _ _ _ ret(w2n out)110 eq_refl U
ltac:(lia)ltac:(lia)_ Tail).
intros z _ End;exact(YbxY z t _ ret _ _ End).
Qed.

Local Lemma Yd7b {F}(s t:state 64 F)out off key src len tail ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
strlit key<>strlit "out" ->strlit key<>strlit "off" ->
w2n out+off+56<=dimword 64 ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=32) ->
evaluate(Ydf8 key src len tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=33 /\code u=Yi /\
Ya u(strlit "out")out /\Ya u(strlit "off")(n2w(off+n)) /\
YML s u(w2n out)(off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Room Length Run.
set(dst:=(out+n2w off)%w).
assert(Place:w2n dst=w2n out+off)by(unfold dst;apply Yq;lia).
pose proof(Yd7u s _ _ _ _ Out Off)as Dst.
change(eval s YaE9=Some(ValWord dst))in Dst.
pose proof(Yht7 s dst src len 32 Code Dst Length ltac:(lia)ltac:(lia))as Effect.
destruct(YflV s t _ _ dst out off 33 _ tail ret Code Out Off KeyOut KeyOff Place Effect Run)
as(u & last & n & Bound & Cu & Ou & Fu & _ & Writes & Tail & G & M).
exists u,last,n;auto 10.
Qed.

Local Lemma YfmN {F}(s:state 64 F)n:
eval s(Const(n2w 32))=Some(ValWord n) ->w2n n<=32.
Proof. intros[= <-];change(32<=32);lia. Qed.

Local Lemma Yht2 {F}(s:state 64 F)z n:
z<=32 ->Ya s(strlit "z")(n2w z) ->
eval s Yd67=Some(ValWord n) ->w2n n<=32.
Proof.
intros Small Z Run;cbn[Yd67 loc eval OPT_MMAP]in Run;rewrite Z in Run.
change(Some(ValWord((n2w 32-n2w z)%w))=Some(ValWord n))in Run.
pose proof(f_equal(fun v=>match v with Some(Val(Word p))=>p|_=>n2w 0 end)Run)as Equal.
change((n2w 32-n2w z)%w=n)in Equal.
rewrite <-(@n2w_sub 64 32 z Small)in Equal.
rewrite <-Equal.
assert(Fit:32-z<dimword 64)by(change(32-z<18446744073709551616);lia).
assert(Value:w2n(n2w(32-z):word 64)=32-z)by(rewrite w2n_n2w;apply N.mod_small;exact Fit).
rewrite Value;lia.
Qed.

Import Qav QA2 Qcw Qfk.
Local Lemma Yhuz {F}(s t:state 64 F)off ret:
Ya s(strlit "off")(n2w off) ->evaluate(YcGp,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w off).
Proof.
intros Off Run.
destruct(Ydl(StoreByte(loc "out")(Const(n2w 248)))_ s t ret(fun a b v R=>YY6(StoreByte(loc "out")(Const(n2w 248)))eq_refl a b _ R)Run)as(u & First & Rest).
destruct(Ydl(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))_ u t ret(fun a b v R=>YY6(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))eq_refl a b _ R)Rest)as(v & Second & End).
assert(V:eval v(loc "off")=Some(ValWord(n2w off))).
2:{ exact(proj1(Yly v t _(n2w off)ret V End)). }
change(Ya v(strlit "off")(n2w off));unfold Ya.
pose proof(YeV(strlit "off")((StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])),u)eq_refl None v Second(or_introl eq_refl))as K2.
pose proof(YeV(strlit "off")((StoreByte(loc "out")(Const(n2w 248))),s)eq_refl None u First(or_introl eq_refl))as K1;exact(eq_trans K2(eq_trans K1 Off)).
Qed.

Theorem Yhvz {F}(s t:state 64 F)out off z ret:
code s=Yi ->w2n out+134<=dimword 64 ->
off<=11 ->z<=32 ->Ya s(strlit "z")(n2w z) ->
Ya s(strlit "out")out ->Ya s(strlit "off")(n2w off) ->
evaluate(Yd66,s)=(Some(panSem.Return ret),t) ->
YML s t(w2n out)110 /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Room Off Z Balance Out Cursor Run.
destruct(Yd7b s t out off "wb" _ _ Yfmx ret
Code Out Cursor ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun n=>Yht2 s z n Z Balance)Run)
as(b & tb & nb & NB & Cb & Ob & Fb & Wb & Rb & Gb & Mb).
destruct(Yd7b b tb out(off+nb) "wsl" _ _ YflN ret
Cb Ob Fb ltac:(discriminate)ltac:(discriminate)ltac:(lia)(YfmN b)Rb)
as(r & tr & nr & NR & Cr & Or & Fr & Wr & Rr & Gr & Mr).
destruct(Yd7b r tr out(off+nb+nr) "wc" _ _ YcGp ret
Cr Or Fr ltac:(discriminate)ltac:(discriminate)ltac:(lia)(YfmN r)Rr)
as(c & tc & nc & NC & Cc & Oc & Fc & Wc & Rc & Gc & Mc).
split.
2:{ exists(off+nb+nr+nc);split;[lia|exact(Yhuz c tc _ ret Fc Rc)]. }
refine(Yeim s b tb t(w2n out)(off+nb)ltac:(lia)Wb _ Gb Mb).
refine(Yeim b r tr tb(w2n out)(off+nb+nr)ltac:(lia)Wr _ Gr Mr).
refine(Yeim r c tc tr(w2n out)(off+nb+nr+nc)ltac:(lia)Wc _ Gc Mc).
exact(YhuA c tc out ret Oc ltac:(lia)Rc).
Qed.
End Qdm1.
