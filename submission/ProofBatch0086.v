From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0046 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0056 ProofBatch0023 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0036 ProofBatch0024 ProofBatch0011 ProofBatch0057 ProofBatch0037 ProofBatch0041 ProofBatch0063 ProofBatch0083 ProofBatch0085 ProofBatch0045 ProofBatch0058 ProofBatch0012 ProofBatch0026 ProofBatch0033 ProofBatch0001 ProofBatch0020 ProofBatch0047 ProofBatch0042 ProofBatch0035 ProofBatch0062 ProofBatch0028 ProofBatch0049 ProofBatch0038 ProofBatch0034 ProofBatch0043 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0061 ProofBatch0060 ProofBatch0066 ProofBatch0084 ProofBatch0082 ProofBatch0077 ProofBatch0080 ProofBatch0008 ProofBatch0010 ProofBatch0081 ProofBatch0078 ProofBatch0067 ProofBatch0073 ProofBatch0074 ProofBatch0075 ProofBatch0059 ProofBatch0079 ProofBatch0072 ProofBatch0070 ProofBatch0025 ProofBatch0065 ProofBatch0076 ProofBatch0071 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0064 ProofBatch0068 ProofBatch0069.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.

Module Qasb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import QtC.
Import QRx QbW4 QbW5 QrT QnI QaA Qmg.
Import Qafy Qaby Qbg Qlm.
Import Qaci QdiO QdiQ QeT Qrr.
Theorem indexed_throwing_generic {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(throwing_call_before_message s t ev empty err (proj1 M) Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_refund_fields s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
apply(indexed_stack_transfer last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(indexed_throwing_reject_branch u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(indexed_throwing_launch u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End Qasb.

Module QcRa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag Qa4 QbC QyL.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qan Qat.
Import QU QxK QaM Qba.
Import QW1 QeT.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variable exit_frame:forall x y,state_frame y=state_frame x ->Q x ->Q y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->has_word x key w ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->calls_here site f args ->
forall x b ls rt err t,reached root start site x ->P x ->has_word x key w ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem operand_throw_sound p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t err,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn [fallthrough_check keeps_operand_on_descent];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold has_word;rewrite(framed_sound key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check (conj eq_refl eq_refl) x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow (conj eq_refl eq_refl) x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QcRa.

Module QcyT.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwA QEK.
Import QJt QG2.
Import QIF Qig.
Import QYj.

Import Qbq Qid Qax Qko Qbc.
Import Qpn QaKx QW1.
Import QJM Qbl.
Import QaK QQ Q5u QgD Qcq QiH Qa8 QaI QaC Qcm.
Import QalA QRm QalX Qbst Q3V QOx.
Import QcwV Qbzm Qaad.
Import QcwW Q9k.
Import Qac7 Qane.
Import QcbP QeT QPx.
Lemma remaining_throw_data {F}(x t:state 64 F) f args b ls rt err:
mapped x ->remaining_setup_call f=true ->QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->
memory_globals t=memory_globals x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs & _ & L & _).
set(en:=set_locals ls(dec_clock x))in *.
assert(Quiet:evm_quiet_fn f=true ->False).
{ intro Q;exact(evm_free_sound (b,en) (proj1 M) (quiet_callee x f args b ls rt (proj1 M) Entry Q) _ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(arithmetic_reader_sound 12 f Read vs b ls rt L en t _ (proj1 M) Run). }
unfold setup_effect_names in Named;apply member_name_in in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
exact(charge_exception_unchanged en t _ err (proj1 M) Run).
Qed.
Lemma setup_leaf_throw_data {F}(x t:state 64 F) q err:
mapped x ->buffer_setup_leaf q=true ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->memory_globals t=memory_globals x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x t _ (proj1 M) Run).
Qed.
End QcyT.

Module QarS.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import QP5 QcyR.
Import QcyS QcbP Qaoz QbW8.
Import QcRa QcyT QeT.
Theorem indexed_handler_throw {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->
(forall x y ex,reached(setup_prefix op)s(price_and_warm name(lookup_tail op))x ->
P x /\placed_frame_buffer x ev ->has_word x name(ev+n2w 240)%w ->
evaluate(price_and_warm name(lookup_tail op),x)=(Some(Exception evm_tag ex),y) ->
P y /\placed_frame_buffer y ev) ->
evaluate(setup_prefix op,s)=(Some(Exception evm_tag err),t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall (x y:state 64 _) p r, J x ->evaluate(p,x)=(r,y) ->memory_globals y=memory_globals x ->J y).
{ intros a b p r (Pa & Ba) E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(indexed_setup_same a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(buffer_data_transfer a b ev Eq Ba)]. }
refine(operand_throw_sound (setup_prefix op)s J J (masked_operand_name op)(ev+n2w 240)%w Same Same
(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf) Key Run).
- apply(operand_leaf_check_sound (setup_prefix op)s J (masked_operand_name op)(ev+n2w 240)%w Same (buffer_warm_leaf op)remaining_setup_call).
+ intros q Allow x y R (Px & B) Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
* exact(Leaf q M Fr Root Geo L x y R (conj Px B) E).
* subst q;split;[exact(original_warm_price_entry x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root Px Word E)|exact(original_warm_buffer x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root (proj1 Px) Word E B)].
* subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(reached_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call _ Tail u last At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
+ intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Data x y _ _ Jx E (setup_leaf_throw_data x y q ex (path_mapped _ _ _ _ M R) L E)).
+ subst q;exfalso;exact(evm_free_sound (original_warm(masked_operand_name op),x) (path_code _ _ (proj1 M) _ _ R)
ltac:(vm_compute;reflexivity) _ _ E ex eq_refl).
+ subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data (set_locals ls(dec_clock x)) y _ _ (Same x (set_locals ls(dec_clock x)) eq_refl Jx) E
(remaining_throw_data x y f args b ls rt ex (path_mapped _ _ _ _ M R) Allow Enter E)).
Qed.
End QarS.

Module QcyU.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q21.
Import Qcl6 QaWr Qa9d QaP.
Import QjU Qmd.
Import QP5 QbDD.
Import Qbeu Qnb Qqr QeT QbVT QYD QcyT QcbP.
Lemma throwing_bind_clock {F} k sh fn args p (s t:state 64 F) err:
evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma priced_callees_quiet {F} f:f=strlit "calculate_delegation_cost" \/ f=strlit "ext_code_of" ->@callee_avoids F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free evm_quiet_fn p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity. }
exact(evm_free_sound (p,x) Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma gate_throw_data {F}(s t:state 64 F) err:
mapped s ->evaluate(delegation_gate,s)=(Some(Exception evm_tag err),t) ->memory_globals t=memory_globals s.
Proof.
intros M Run;unfold delegation_gate in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@avoids_evm_error F QYD.delegated_warm).
{ intros a b ex Code E;exact(evm_free_sound (QYD.delegated_warm,a) Code eq_refl _ _ E ex eq_refl). }
pose proof(raise_before_suffix _ _ s t err (proj1 M) Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(remaining_throw_data s z (strlit "charge_gas") [RField 2(Var Local(strlit "dl"))] b ls rt err M eq_refl
(ex_intro _ vs (conj A(conj L Tick))) B).
Qed.
End QcyU.

Module QdiR.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q21.
Import Qcl6 QaWr Qa9d QaP.
Import QjU Qmd.
Import QP5 QbDD.
Import Qbeu QcyU Qaoz QeT.
Theorem throwing_local_dispatch_price_and_warm {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) ->
(indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(placed_frame_buffer s ev ->placed_frame_buffer t ev)) \/
exists u last key,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\has_word u(strlit "code_address")key /\lookup_key u bs tx key /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
- exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (proj1 Ms) (priced_callees_quiet _ (or_introl eq_refl)) At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & BodyAt & Body & Exit).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fd L)as ->.
assert(RealPrice:reached scope dispatch cost_program en).
{ apply(Origins _ _ (strlit "calculate_delegation_cost") [Var Local name] cost_program ls rt At (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(throwing_bind_clock _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Aen:has_word en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(placed_frame_buffer s ev ->placed_frame_buffer z ev) /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
assert(R:reached anchor origin(function_body guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch (set_locals l(dec_clock en)) y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data s (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Root ltac:(destruct Geo as[->|G];lia) (Same s (set_locals l(dec_clock en)) eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[code_addr|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq delegation_gate rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq delegation_gate rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(delegation_gate,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(gate_throw_data g u err (path_mapped _ _ _ _ M G) Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg & _ & Bg & _).
assert(Eout:state_frame t=state_frame u)by exact Exit.
assert(Data:memory_globals t=memory_globals z)by(exact(eq_trans(f_equal (@memory_globals _) Eout) Mg)).
split.
- exact(indexed_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first
Data (eq_trans(f_equal (@memaddrs _ _) Eout) Dg) (eq_trans(f_equal (@be _ _) Eout) Bg)
(conj Pz(conj Iz Hz))).
- intros Buf;apply(buffer_data_transfer z t ev Data).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply bind_same. }
destruct(priced_gate_lookup_indexes g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (lookup_indexes_data z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (priced_lookup_key_data z g _ _ _ Pr eq_refl eq_refl eq_refl) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:has_word g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply bind_same. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(priced_gate_setup g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
- split.
+ intros Buf;apply(priced_gate_buffer g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold has_word;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(priced_gate_handles g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) Hz (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
Qed.
End QdiR.

Module QdiS.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QG2.
Import Qac7 Q21.
Import QjU Qmd.
Import QP5 QbDD QcQ6.
Import Qbeu QcyU Qaoz QeT QdiR.
Theorem throwing_local_dispatch_two_lookups {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name (actual_code_binding rest))s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name (actual_code_binding rest),s)=(Some(Exception evm_tag err),t) ->
(indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(placed_frame_buffer s ev ->placed_frame_buffer t ev)) \/
exists u last,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(throwing_local_dispatch_price_and_warm input ctxt s0 k sys dispatch anchor origin s t err lower name (actual_code_binding rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as[Early|(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit)];[left;exact Early|right].
unfold actual_code_binding in Bind,Body.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M Bind)) (priced_callees_quiet _ (or_intror eq_refl)) Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _ (strlit "ext_code_of")[Var Local(strlit "code_address")] b ls rt Bind (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(throwing_bind_clock _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl (lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Fr Root ltac:(destruct Geo as[->|G];lia) (message_setup_same u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu) Hu Call)as(Pz & Hz & Bz).
pose proof(initialized_lookup_indexes input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Real) U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl(lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(message_setup_same z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(lookup_indexes_data z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QdiS.

Module QdiT.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag Qa4 QbC QyL.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qan Qat.
Import QU QxK QaM Qba.
Import QW1 QeT.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variable exit_frame:forall x y,state_frame y=state_frame x ->Q x ->Q y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->
forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->returned_invocation root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->calls_here site f args ->
forall x b ls rt err t,reached root start site x ->P x ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem fallthrough_throw_sound p:fallthrough_check leaf allow p=true ->
forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn [fallthrough_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check (conj eq_refl eq_refl) x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow (conj eq_refl eq_refl) x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QdiT.

Module Qasc.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic QgD Qcq.
Import QjU Qaom Qane.
Import QP5 QcyR.
Import QcyS QcbP Qaoz QbW8.
Import QcRa QcyT QeT.
Import QarS QdiS QdiT.
Theorem indexed_setup_exception {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->
evaluate(setup_prefix op,s)=(Some(Exception evm_tag err),t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall (x y:state 64 _) p r, J x ->evaluate(p,x)=(r,y) ->memory_globals y=memory_globals x ->J y).
{ intros a b p r (Pa & Ba) E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(indexed_setup_same a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(buffer_data_transfer a b ev Eq Ba)]. }
refine(indexed_handler_throw input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R (Px & B) Word E;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(throwing_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y ex lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as[(Done & Frame)|(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(fallthrough_throw_sound (setup_prefix op)s J J Same Same buffer_setup_leaf remaining_setup_call
(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call)
Call _ _ _ Tail u last ex At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval (setup_leaf_throw_data a b q rv (path_mapped _ _ _ _ M Reach) Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data (set_locals ls(dec_clock a)) b _ _ (Same a (set_locals ls(dec_clock a)) eq_refl Ja) Eval
(remaining_throw_data a b f args body ls rt rv (path_mapped _ _ _ _ M Reach) Allow Enter Eval)).
Qed.
End Qasc.

Module Q2f.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaT QeP Qdg Qdv Qay Qax QiE QgY QbP Qbc QT.
Open Scope N_scope.
Import Qai Q9p.
Theorem cut_dispatch_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U Pairs Site Bound.
refine(paired_source_arena dispatch_arena_observer start s frame_dispatch_call lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Q2f.

Module Qasd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac Qbf QaT QbF QbA QaR Qb1 QdF QGb Qa0 QcZ QbJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbpP QaO QkP Qai QeP Qct Qdm QnF.
Lemma dispatch_cursor_cut {F}(start s:state 64 F)lower ev rec:
code start=guest_table ->banked_prefixes start ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->lower<=clock s ->startup_stack s ev rec ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut (_ & Cur & _).
destruct(recover_route _ _ _ _ start s dispatch_iteration_route C At)as(iter & I & R).
destruct(reached_iteration_prefix start iter C I)as(head & pre & H & Path & On & Iter);subst iter.
assert(Route:forall ds p (x:state 64 F) q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b & u & _ & Edge & Tail);pose proof(child_clock_bound _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(frame_loop_enter pre On)as(w & _ & _ & Nz);lia. }
destruct(narrow_pair_history QG.entry_call start lower (lower+1) ltac:(lia) U P)as(U1 & P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)
as(child & ptr & tail & root & stack & ((_ & Prev & _) & (base & cap & top & _ & _ & Top & Bound & _) & _) & _).
pose proof(f_equal (@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as <-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End Qasd.

Module QaqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac Qbf QaT QbF QbA QaR Qb1 QdF QGb Qa0 QcZ QbJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaa Qaf QT QbpP QtP Qaer QSY Qao QbY Qcl.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).
Theorem system_frame_prefix {F}(start sys x:state 64 F):
code start=guest_table ->reached QG.entry_call start system_body sys ->reached system_body sys frame_loop x ->
exists head,reached system_body sys driver head /\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s ->
(p=driver_sequence ->exists head,reached system_body sys driver head /\s=initial_frames head) /\
(p=frame_loop ->exists head,reached system_body sys driver head /\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(concrete_parent sequence_header start s t p driver_sequence (proj2 internal_driver_sites) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as <-;reflexivity end.
- pose proof(concrete_parent loop_header start s t p frame_loop (proj1 internal_driver_sites) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+ destruct(seq_child_cases _ _ _ _ _ Edge)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head & H & ->);exists head;split;[exact H|constructor].
+ destruct(proj2 IH eq_refl)as(head & H & Seen);exists head;split;[exact H|exact(next_driver_prefix head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.

Theorem system_iteration_prefix {F}(start sys x:state 64 F):
code start=guest_table ->reached QG.entry_call start system_body sys ->reached system_body sys frame_iteration x ->
exists head pre,reached system_body sys driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(concrete_parent frame_iteration_header start s x p frame_iteration (proj2 iteration_parent) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(system_frame_prefix start sys s C Base Here)as(head & Begin & Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold enters_loop;match goal with G:eval s frame_guard=Some(ValWord ?w), NZ:?w<>_,Cl:clock s<>_ |- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.

Theorem system_dispatch_prefix {F}(start sys head a:state 64 F):
code start=guest_table ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head frame_dispatch_call a ->
exists pre,driver_prefix head pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(recover_relative_route _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & I & R).
destruct(system_iteration_prefix start sys iter C Base I)as(h & pre & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End QaqA.

Module QasW.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 Qay QjJ.
Import QkP Qasd.
Lemma indexed_throwing_suffix input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
indexed_stack_state last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(indexed_setup_exception input ctxt s0 k sys head (w2n op) en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Early)
as(((_ & _ & S & _) & I) & _);exact(conj S I).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(reached_domain _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(message_setup_same pre g ev rec root bs pl rows n bo arr tx log builder msg fence first (eq_sym Data) Dom Byte Pre)as(_ & _ & Stack & _).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre (eq_sym Data) Dom Byte)as Ig.
exact(indexed_stack_transfer mid last ev rec bs pl rows n bo arr tx log builder msg fence first End
(indexed_throwing_generic g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem indexed_throwing_handler input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
indexed_stack_state last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_lookup_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(indexed_stack_transfer z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(indexed_throwing_suffix input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place (reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval).
Qed.
End QasW.

Module Qaty.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 Qay QjJ.
Import QkP Qasd.
Import QaqA Qmi QCs.
Import Qar9.
Import QasW QaK.
Theorem quiet_dispatch_step input ctxt s0 k sys head a b (op:word 8) lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
warm_buffer_live bs pl rows n bo arr tx log builder msg fence first a ->
indexed_driver_live b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf).
pose proof(proj1 Stack)as Ev;unfold active_child in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound (evaluate_clock _ _ _ _ Step))as Time.
pose proof(cut_dispatch_arenas start a lower M (Qav.declaration_base _ _ _ D) U P Site Time)as Arena.
destruct(dispatch_cursor_cut start a lower ev rec (proj1 M) Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:message_setup_state a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(indexed_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec [] ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr (or_introl eq_refl) Fetch Ix Ready Buf Step)as[Done|[exn [z Fail]]];[exact Done|].
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(indexed_throwing_handler input ctxt s0 k sys head op lower ev rec [] ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr (or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(indexed_dispatch_catch a z b exn bs pl rows n bo arr tx log builder msg fence first
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
destruct(indexed_stack_transfer last z ev rec bs pl rows n bo arr tx log builder msg fence first
End Thrown)as(Sz & Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End Qaty.

Module QcRb.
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
Open Scope N_scope.
Import Parameters.
Import Qao QU QJ QT QN QaB QQ Qac QFu QPg Qsr Qdk QbO QaT Qbf Qjf QBs Qaa Qdd QcY.
Local Opaque evaluate guest_table.
Import QJu Qmg Q3I QvO Qee Qct.

 
Import Qmi QgM QafW.
Lemma warm_dispatch_catch {F}(s z t:state 64 F) exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first z ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M (ev & rec & a & b & Fr & Low & Gap & L) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(linked_frame_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_linked_memory entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(active_warm_frame bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End QcRb.

Module QdiU.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Open Scope N_scope.
Import finite_map.
Import QN QmK QJ Qa5 Qbs.
Local Opaque evaluate source_work guest_table function_body.
Import asm.
Import Q4V Qjr Qat Qac Qcz QU.
Import QFt QaRt Qe5 QbvW QU2.
Import Qp6.
Import Qb6 QmN Qag.
Import Qab Qaq Qmg Qea Qel QdZ QbC Qaa.

Import QgM.
Import Qnc Qyo QgD.
Theorem buffered_checked_call {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
quiet_generic_arguments en /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
(forall ev rec,frame_record ev ->buffered_stack mid ev rec ->buffered_stack t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ (reached_root p s) Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(buffered_frame_transfer fin t ev rec End).
exact(buffered_phrase after_started post fin ev rec 1 _ started_tail_checked Mp Fr (buffered_frame_transfer mid post ev rec eq_refl Im) Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QdiU.

Module QcRc.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QwA Qrd.
Import Qcq.
Import QjA QcQW.
Import QGn.
Import QFt QahF Qmg.
Import QcQ5 QJu QaqU Qai Qap Qa6 QvD Qct.
Import QgM Qmi.
Import QdiU Q8o Qyo Qnc QCs QgD.
Definition quiet_launch_buffer {F}(start:state 64 F) bs pl rows n bo arr tx log builder rootmsg fence first :=
forall f caller s t ev rec tail a b, reached QG.entry_call start (function_body f) caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) caller begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
placed_frame_buffer s ev ->active_buffered_frame t.
Theorem buffered_quiet_handler_live {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (function_body(opcode_decl op))s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
P s ->placed_frame_buffer s ev ->evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tracked_lookup_root_live op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto) Ms Ars Ar Geo Fr SeparatedRanges Stack (conj Buf Entries) Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(buffered_checked_call op _ u last ret Op eq_refl Cut (path_mapped _ _ _ _ Ms Suffix) Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(indexed_handler_setup input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Handler Suffix) U Saved Time Floor Order Op (proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges (conj AtU Iu) Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(message_setup_same pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:lookup_handles en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
pose proof(buffer_data_transfer pre en ev (eq_sym Data) Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(rejected_generic_buffer en mid ev rec flag
(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben) Call Zero)as(_ & Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(buffered_frame_transfer last t ev rec End (SuffixTransfer ev rec (proj1 Geo) Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
apply(active_buffer_transfer mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind (reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE) ArsE ArE Geo Ien
(linked_memory_shared_child en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE (proj1 Geo) LinkE)
Call Args Floor Ben).
Qed.
End QcRc.

Module QdiV.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QaL Qbu QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QwA QW1 QJt Qacv.
Import QG2 Qaow Qaic Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD Qku.

Import QcQ8.
Import Qmi.
Import QcRc QCs.
Theorem buffered_quiet_dispatch_live input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->placed_frame_buffer s ev ->evaluate(frame_dispatch_call,s)=(None,t) ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame t \/
(exists exn z,evaluate(dispatcher,dispatch_entry s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(reached_dispatch_entry driver head s t (n2w op) C Site Fetch Call)as Ds.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
destruct(frame_call_execution s t (n2w op) j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(call_handler_return driver head (dispatch_entry s(n2w op)) z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals s)as Data.
pose proof(buffered_quiet_handler_live input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo (indexed_handles_frame s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data (f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Live)(buffer_data_transfer s en ev Data Buf) Body Launch)as Good.
assert(Same:state_frame(set_locals(locals s)z)=state_frame last)by exact End.
left;exact(active_buffer_transfer last _ Same Good).
Qed.
End QdiV.

Module QdiW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import QtC.
Import QRx QbW4 QbW5 Qrr QrT QnI QaA Qmg.
Import Q9Y Qaby Qaci QeT.
Local Example refund_quiet:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.
Import Qnc Qyo QgD.
Lemma buffered_throwing_reject_branch {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->buffered_stack t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw (refund_slot 64 "gas") _ s t rv (proj1 M) eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw (refund_slot 72 "reservoir") _ u t rv (proj1 (mapped_preserved _ _ _ _ A M)) eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv (proj1 (mapped_preserved _ _ _ _ B (mapped_preserved _ _ _ _ A M))) refund_quiet End)as(w & Cond & Push).
pose proof(buffered_refund_store s u ev rec (gas_addr(strlit "ev")64)(Op Add [gas_load(strlit "ev")64;Var Local(strlit "gas")]) eq_refl Fr I A)as Iu.
pose proof(buffered_refund_store u v ev rec (gas_addr(strlit "ev")72)(Op Add [gas_load(strlit "ev")72;Var Local(strlit "reservoir")]) eq_refl Fr Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(buffered_optional_refund v w ev rec Mv Fr Iv Cond)as Iw.
exact(buffered_phrase reject_push_tail w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Iw Push eq_refl).
Qed.
End QdiW.

Module QdiX.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import MessageFields Qmg QtC QeH QGK QqG QdP QaK Qct.
Local Opaque evaluate guest_table.
Import QahG QgM QYm Qh7 Qqr QeT QagI Qjr Qbg.
Import Qnc Qyo QgD.
Lemma buffered_throwing_launch {F}(s t:state 64 F)ev rec err:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->
buffered_stack t ev rec.
Proof.
intros M Fr I Run.
destruct(throwing_prefix_path _ _ _ Qvn.child_binding_cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(v & last & Path & Here & Bind)].
{ exact(buffered_same_data s t ev rec
(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s t _ (proj1 M) Early) I). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s w None (proj1 M) Prefix)as Keep.
pose proof(buffered_same_data s v ev rec
(eq_trans(eq_sym Data)Keep) I)as Iv.
assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound (function_body guestFn_child_message,x) Code ltac:(vm_compute;reflexivity) _ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _ (strlit "cm") One (strlit "child_message") binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct(buffered_child_allocation (set_locals ls(dec_clock v)) mid ev rec gas bank val Cv Fr
(buffered_frame_transfer v (set_locals ls(dec_clock v)) ev rec eq_refl Iv) Typed Body)as([m ->] & Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
apply(buffered_frame_transfer fin t ev rec (eq_trans Exit End)).
exact(buffered_same_data site fin ev rec Same
(buffered_frame_transfer mid site ev rec eq_refl Im)).
Qed.
End QdiX.

Module QaNq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import QtC.
Import QRx QbW4 QbW5 QrT QnI QaA Qmg.
Import Qafy Qaby Qbg Qlm.
Import Q9Y Qaci QdiW QdiX QeT Qrr.
Import Qnc Qyo QgD.
Theorem buffered_throwing_generic {F}(s t:state 64 F)ev rec err:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->
buffered_stack t ev rec.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(throwing_call_before_message s t ev empty err (proj1 M) Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:buffered_stack u ev rec).
{ apply(buffered_refund_fields s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
apply(buffered_frame_transfer last t ev rec End).
destruct Cases as[->| ->].
- exact(buffered_throwing_reject_branch u last ev rec err Mu Fr Iu Branch).
- exact(buffered_throwing_launch u last ev rec err Mu Fr Iu Branch).
Qed.
End QaNq.

Module QdiY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qef QKP Qct.
Import QmO QgM.
Import Qjf QmN Qb6 Qbu QaL Qjr.
Import QiK Qqg QeK QJa QQ QSj Qafq QtG Qaj QaC.
Import QV7 Qat QeC.
Import Qca QYO Qba.
Import QwA QbMp Qcq.
Import QjA.
Import QcQ9 Qmg QGn.
Import Qnc Qyo.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_buffered_throws {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
(placed_frame_buffer s ev /\lookup_handles s bs pl rows count bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows count bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(throwing_operand_binding _ _ _ _ _ _ _ _ _ _ _ Price (proj1 M) Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;exact(buffered_same_data s t ev rec Same (conj (proj1 Live)(proj1 Buf))). }
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(mapped_preserved _ _ _ _ Call M)).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind (proj1 Buf))as Bmid.
pose proof(operand_binding_lookup_handles s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr (proj1(proj1 Live)) Bind (proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr (conj Bmid Hmid) New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(buffered_frame_transfer last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem throwing_buffered_operand_prefix {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->frame_record ev ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\has_word u(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold operand_suffix,message_operands.
destruct(scan_message_operands 8(function_body(opcode_decl op)))as[q price]eqn:Cut;cbn.
destruct(scanned_buffered_throws (masked_operand_name op) 8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live (reached_root _ s) ltac:(discriminate) Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QdiY.

Module QdiZ.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag QpV.
Import QzW QmN Qjf.
Import QwA.
Import QcyJ Qcq.
Import QjA QcyK.
Import QdiY Qmg.
Import Qnc Qyo.
Theorem throwing_buffered_root_live {F} op(s t:state 64 F) ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->frame_record root ->
(root=ev \/w2n ev+280<=w2n root) ->startup_stack s ev rec ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->child_message_links s ev msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
has_word u(masked_operand_name op)(ev+n2w 240)%w /\(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\guest_arenas u /\child_arena u rec /\startup_stack u ev rec /\child_message_links u ev msg /\
linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(linked_memory_shared_child s bs pl rows n bo arr tx log builder msg fence first root ev a b G (proj1 Geo) Links)as Child.
destruct(throwing_buffered_operand_prefix op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M (proj1 Geo) Buf (conj Stack Child) Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(above_frame_keeps_handles s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:child_message_links u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold child_message_links;split;congruence. }
exact(linked_memory_shared_child u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QdiZ.

Module Qdi0.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM Qwq Qef Qgh Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 Qay QjJ.
Import QkP Qasd.
Import QgM Qnc Qyo QaNq QdiZ QvD.
Lemma buffered_throwing_suffix input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
buffered_stack last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(indexed_setup_exception input ctxt s0 k sys head (w2n op) en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Early)
as(((_ & _ & S & _) & I) & Bt).
exact(conj S Bt).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
destruct Pre as(_ & _ & Stack & _).
apply(buffered_frame_transfer mid last ev rec End).
exact(buffered_throwing_generic g mid ev rec exn
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)
(buffered_same_data pre g ev rec (eq_sym Data) (conj Stack Bpre)) Throw).
Qed.
Theorem buffered_throwing_handler input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
buffered_stack last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_buffered_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(buffered_frame_transfer z last ev rec End).
exact(buffered_throwing_suffix input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place (reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval).
Qed.
End Qdi0.

Module QcRd.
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
Open Scope N_scope.
Import Parameters.
Import Qao QU QJ QT QN QaB QQ Qac QFu QPg Qsr Qdk QbO QaT Qbf Qjf QBs Qaa Qdd QcY.
Local Opaque evaluate guest_table.
Import QJu Qmg Q3I QvO Qee Qct.

 
Import Qnc QCs Qyo.
Lemma buffer_dispatch_catch {F}(s z t:state 64 F) exn:
mapped z ->active_buffered_frame z ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
active_buffered_frame t.
Proof.
intros M (ev & rec & Fr & Gap & L) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(buffered_frame_transfer z entry ev rec eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_buffer entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(active_buffer_transfer u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End QcRd.

Module Qatz.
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
Import SourceSemantics Parameters.


Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 Qag Qaj Qaa QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qay Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qbu Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qac Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qbx Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import QaF QaN Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC Qa8 QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2 QyI QgM.
Import Quo QzH Qhb QAa QfA QmO QzV Qku Qsf.
Import QuH QpV QzW QmN Qjf Qp6 QmK Qb5 Qrd Qxs Qbt.
Import QbK Q77 Q5u Q3u Qbo QxK Qaad Qbl Q3V Q9k Qcg QwA.
Import QW1 QRm QEK Qgc Q2n Q2b Qba Q6O Qac6 QYD QalA.
Import QuU QamH QalX QOx Qcq QgD Qamt Qi5 QZV QadZ.
Import Qaic.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qac7 Q21.

Import Qte.
Import Qvn Qti.
Import QaW Qc6 Qqu Qkl Qbh Qbg QqM QvD Qwq Qef Qgh Qi7 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import QyI Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 Qay QjJ.
Import QkP Qasd.
Import QaqA.
Import Qar9.
Import QasW QaK.
Import Qmi QgM QcRb.
Import QcRc QdiV Qdi0 QcRd Qyo QCs.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b (op:word 8) lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->let main:=function_body guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
warm_buffer_live bs pl rows n bo arr tx log builder msg fence first a ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf) Launch.
pose proof(proj1 Stack)as Ev;unfold active_child in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound (evaluate_clock _ _ _ _ Step))as Time.
pose proof(cut_dispatch_arenas start a lower M (Qav.declaration_base _ _ _ D) U P Site Time)as Arena.
destruct(dispatch_cursor_cut start a lower ev rec (proj1 M) Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:message_setup_state a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(buffered_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec [] ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr (or_introl eq_refl) Fetch Ix Ready Buf Step Launch)as[Done|[exn [z Fail]]];[exact Done|].
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(buffered_throwing_handler input ctxt s0 k sys head op lower ev rec [] ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr (or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(buffer_dispatch_catch a z b exn
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
exists ev,rec;exact(conj Fr(conj Gap(buffered_frame_transfer last z ev rec End Thrown))).
Qed.
End Qatz.

Module QpO.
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
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae.
Import QeH.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5.
Import QdZ Qiv QbM Qjn QbC Qag.
Import Qir QiU Qht.

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.
Import QH2 Qmy Qwz Q1u QBf Qg1.
Import Qqd QacR QTC QAk QdP Qeg.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qaf Qav QbA QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff Qjt QfD QaT QaF.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.

Import Qa9 QGD QaP Qad Qdm.
Import QLC Qbf Qfm QiD Qh3 QuO Qc6.
Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.
Import Q4N Qx5 QkP QhB Qay Qdl QbD QiZ Qnw Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import Qul Qhf QFz.
Import SourceSemantics.
Import Qdf Qdk Qac Qat Qhv Qfv QaM.
Import QkN Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qg4 Qs6.
Import Qdl.

Import QDb.
Import Qlp QeH Qiv.
Import QdZ QIh QPh Qc6.
Import QOp QAS QH2 QBI.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QGD QpQ QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad QwD QAk Qeg Qct QdP QnF QiG Qmy Qa4.
Import QeK Qiu QaK.

Import QTC Qi0.
Import QLT QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk Qqd Qxq.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn QWn Q5L.
Import QiV QgD QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai QaW Qb5 Qxl QIN QpA Qae QbP Qhx QdS Qbl Qbt Q5K Qach Q3J QyP Qgf QjZ Qa7 QbC QHO QiD QiZ Qnw Qh3 QEs QqO QAd Qjj.
Import Qig Qcq Qea QCa Qxe QP0 Qrb Qdm.
Import Q7o QaT QmC QFz Qee Qjt QLC QhB QfD Qac QpR Qhf.
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qca.
Import QqM QvD Qwq Qgh Qwi QaX Qeh Qb2.
Import Qad6 Q8G.
Import Quo.
Import QjA QaeE.
Import Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ QiZ.
Import QFk QLw.

Import QFZ QrD.
Import Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import Qx6 QMC QxO Qdv.
Import QzM QCC QyT.
Import QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m.
Import Q69.
Import Qab2.
Import QadG.
Import Qpg QwD Qxq QZ1 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QnD QP6.

Import QF6 Qua Qsp Qj0 Qiz QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG Qa8 QwQ.

Import QfA QNC Qsr Qdk QkE QaU.

Import QJw.
Import Qq3.

Import QrZ QmY Qa1.

Import QcP QaO Qtr.
Import QkP Qadw QIP.

Import Qs6 QNm QsK Que QNb QIq QcV QaD.

Import QacT Q4N QafN Qah1.
Import QAy QEZ Qqj.


Import Qul.
Import Qafy QahF Q8o QRx Qlm QrT.
Import QbE.
Import Q9Y QAJ Q7R QdR Qaby Qrr QXS QHO.


Import Qzn Qay Qcq QmK QmG QiK Qkz QEs QqO QhG Qig Qa7.
Import QFt Qp6.
Import Qaci Q6x.

Import MessageFields Qmg QtC QeH QGK QqG.
Import QahG Qh7 QagI.
Import Qnc Qyo QgD.
Import QyP QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qjr.
Import QCJ Qbu.
Import Qacj QqL QWV QWo Qcu QaA Qbs Qbg.


Import QpT.

Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO.
Import Ql1 QrP QET.
Import QjM QlD.
Import QiO Qbp QEP.
Import Qdf QDW.
Import QrW Qhb QbS.
Import QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH.


Import Qbo Qno QbK Qkd.
Import Q3d QmZ.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV QmE Qc7 QjJ Qfc QaC.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QJf QUw Qwd Q8A Q0x Qwc Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.

Import Q4y Q2T Qm6 QEg.
Import Qeg QBI QhC QgV QAS QaI QaB Qa9.
Import QgM Qef Q76.
Import Qaok QaoH Qaol QeR QLm Qax Qame Qb5.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import QarM Qaqy Q1d Qnr QapI QjC QaP.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD Qjt QND Qdm QFu.
Import QsE Qc0 Qvw QaQ Qhf Qiy Qh3 QcQ QEE.
Import QpK Qr6 QcW QhR QcJ QjX QQ QG QN QT Qak Qav QJ Qad Qae.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QdP Qct QaW QpA QmC QY Qaq QZ Qbz Qbt Qab Qaa Qac Qag Qaj QaF Qao QU Qah ProtectedGlobal QaK QaT Qbf Qaf Qa4 QbO Qar QcY QaM Qbq Qb6 Qan.
Import QalK.
Import QI1 Qro QIr Ql7 Qih QGD QAk Qi0 Qam QpQ.
Import QLT Qhq QQQ Qar8 Qbh.
Import QanQ QamK.
Import QamL QMu.
Import QNx.
Import ffi.
Import QvW Qb5 Qr3.
Import Qpx Qta QU QbO QaB.
Import QCp QqK Qec QeW.
Import Qp4 Qc7.
Import Qa8 Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl QCd Qkk.
Import QEa Qvp Qs2 Qee QaT.
Import QoN.
Import Qbs.

Import Qbo QbK.
Import Qow Qcl Qyv QmZ.
Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.
Import QY.
Import QG Qmn Qvu Qai Qah Qcm Qcn QJ Qaf QT QN Qak QbS Qav Qaq QeV QaR QaK Qaa Qac.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv Qay QwM Qd7 Qeq QgK QgN QgT QdP Qao QZ Qaj QQ QbM Qbz QK3 Qab Qbm QaC QaI.
Import Qca Qlt Qjt Qa4 QpW Qag QfA Qau QEU Qc6 QcP.
Import QsB Qr4 QeR QbC Qbl Qce QaO Qan Qbt.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkl Qkn QaN QhA Qaiu.
Import QoT Qex QLC QmC.
Import Qro Qiy QkP QdF Qct Qdm QeB.
Import QoS Qp7 Qb1 QbF QbA Qx5 Qbf QcY QaF.
Import QNx Qhf Qul QbD.
Import Qaw Qbd Qb4 Qe3 QSP Qbn QbU Qp9 QjA Qi5.
Import alignment.
Import QyR QGJ Qaw QaY Qfs Qai QeF QZ QfY QfM QN QT.
Import QJ Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import QG Qbm QbJ QeD Qau QQ Qao Qa1 QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae.
Import QbR Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qaz QeG Qev Qa2 Qar Qcb Qd3 QdE.
Import Qe3 QaE Qbj QaS Qcr QcU QaX QeE QgC QbI Qam QbU.
Import Qbd QeS Qdu Qbe QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qc2 Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qaq Qgh QWF QXl QqM QPp QUy.
Import QWG Qqq QaH Qbh QQb QPJ Qy0 Qsl Qg2 QD4.
Import Qgn QNv QL7 QLv QL8 QX0 QhL QWH QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 Qbz QbD Qrm QuR Qko.
Import Qhj QaI QaC QaZ QaM Qo5 Qrr QmY QaU Qfn.
Import QrT Qlm Qqg QrZ Qce Qu1 Qk3 Qbs QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qc6 Qqu.
Import Qkl Qbg QvD Qwq Qef Qi7 Qwi Qeh Qb2.



Import QYD QalA.
Import QuU QamH QalX QOx Qamt Qi5 QZV QadZ.


Import Qac7 Q21.

Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV.
Import Qsf.
Import Qac Qag.
Import QzW QmN.
Import QuH QaL QpV.
Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5 Qaj.
Import QxK Qaad Qbl QmK.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba Qa8.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.
Import QjA.
Import QP5.
Import QaR QaN QaF QbO QcY Qct QJu QmC QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qb1 QIH Qmz Qku.
Import QaqV.
Import Q3B Qaqz Qmg Qaf Qaa QcP.
Import Qari Qarj Qafq QwA Qjf Qbu.
Import QarQ QarR QaqU Qp6 QGn.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 Qay QjJ.
Import QkP Qasd.
Import QaqA Qmi QCs.
Import Qar9.
Import QasW QaK.
Import Qp9 Qaty Qasu QrH QhW Qmq QdF QiR QaB.
Import Qatz.

Import QEg QanQ QamL.
Import words alignment.
Import Ast HostMemory.
Import Qaon Qav Qap Qak QHp QbQ Qey Qaa Qha Qmk Qbk.

Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU QZ QY.
Import QcH Qe9 Qft Qgi QhE Quq QcU.
Import QcV Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import Qbx QaA QeY Qat Qqc Qi8.
Import Qj3 Qei QbI Qah QqC.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import panSem.

Import Qaqv QFH Qha.
Import QJx QcO QhX QkX Qhc.
Import QO6.


Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 QbR.
Import Qak QcG QdH Qbw Qdn QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav Qaj QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge.
Import Qgs Qgp Qgq Qfr.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN.
Import QeG.
Import Qev Qd3 QdE Qe3 QaE.
Import Qbj Qcr QcU.
Import QAe.
Import Qxr.

Import Qco.


Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qat.

Import QaA QU QQ Qp3 Qab QJ Qac.
Import Qj3.
Import QeE QgC QbI.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.

Import QkB.
Import QGJ.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import Qaz QQb Qy0 Qsl.
Import QGz.

Import QL7.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import QvA.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG.


Import Qe6 QgY Qot Qbi.
Import QbK.
Import QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qad QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QaP QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import QKk QIr Qiy QXS.
Import QpR Qhf Ql7 Qxq QaQ Qbk.
Import Qae QbP Qhx QIN.
Import QdS Qxe.
Import QP0 Qig QEs QqO Qaa Qjj.

Import Qa1 QQF QSW QTi.
Import Qah Q3l QDa QapZ QCm QuD Qfm.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import QND Qdm Qbt.
Import QwJ Qer Qiy Qh3.

Import Qro QIr QGD.
Import Qk2 Qnj QBN Qy9 Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrV.



Import QmE.


Import QgQ QfP.

Import QQM Qk3 QJC.


Import QTG Qkn.

Import QVl.
Import QSV QJq QU4.
Import QHK QVU QT9 QQZ QQN Qd7 ProtectedGlobal.


Import Qox QSG QFQ.
Import QhI Qca QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF7 QMn QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW QdT Qho Qg4.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QAk QaaM Qad4.

Import QUf QcQ.
Import Qb4 QaE Qfx Qab Qbd Qg2 Qhr.
Import Qbh Qb8 Qcr QaX.
Import Qeh.
Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import QLT Ql8 Qbf QaP.
Import Qpg Qxq QwD.
Import Qp9.
Import Qqy Qqk.
Import QpQ.
Import Qi7 Qhe QaW QbE QbM.
Import QnD Qhb Qqo QLC Qag.
Import QaaN Qjt Qff Qs2 QfD Qex Qa4 QZ1 QsB Qah Qrc Qcm.
Import QpR Qbk.
Import Qakx QanB QbS.
Import QZx.
Import QHq QaQ.
Import Qq8 QgE Qm4 Qfv.
Import QfS Qfo Qkw Qba QaZ Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt QTK QIq Qcz.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QI1 Qi0 Ql7 Qhf QQQ Qih QsK.
Import QU QaU Qat QgV Qau Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qaw Qa3 QY Qh6 QD4 Qgn QaD Qa2 Qac QbL Qbw QaH Qam Qar QaJ Qad Qbe QaS Qd4 Qb2.
Import Qajv QIB QsN QbP Qey QhL Qi5.
Import QafW Qct.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qpy Qqr Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QGn QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QkH QalC Qmg QanC QqL Qm6 QcP.
Import Qb1 Qyo Qnc QKt Qaj.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QgM QhW QD3 QDE Qef.
Import Qar9 QJu QIH QjA Qasu Qmz QrH.
Open Scope N_scope.
Import Qp9.
Local Opaque guest_table guestAst evaluate dispatcher.

 



 



 



Import Qh3 QGn.
 
Lemma executing_scratch_ptr {F}(s:state 64 F) ev rec:
executing_stack_state s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-.
exists top;split;[exact T|lia].
Qed.

 
Theorem selfbalance_rj2 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_op_selfbalance)h ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee);destruct o;exact Good || contradiction. }
pose proof(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(indexed_stack_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:gas_cell mid ev 112=Word cm).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid cm 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached(function_body guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(indexed_stack_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(rj_frame mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Key:lookup_key en bs tx target).
{ destruct TK as[Lo|[(Hi & Fit)|Gen]].
- exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp & Kb).
assert(Ka:has_word en(strlit "addr")target)by(unfold has_word,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root GetAt) U P Body ltac:(lia) N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
refine(rj_frame fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(checked_stack_keep last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(mapped_preserved _ _ _ _ Body Mm)N
(rj_frame z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.

 






 
End QpO.

Module Qark.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import SourceSemantics.
Import QJx Qb7 Qic Qcc QcO QhX QkX Qhc.
Import QO6.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qr3.
Import Qta.
Import QCp QqK Qec QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QBH QA2 QhV.
Import Qks.
Import Qdl QCd.
Import QEa Qvp.
Import QoN.



Import Qow Qcl Qyv QmZ.
Import QSG.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW Qho.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QaaM Qad4.

Import QUf.
Import Qfx Qhr.


Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import Ql8.
Import Qxq QwD.

Import Qqy Qqk.


Import QnD Qqo.
Import QaaN Qff Qs2 Qrc.
Import QpR Qbk.
Import Qakx QanB.
Import QZx.
Import QHq.
Import Qq8 QgE Qm4.
Import QfS Qfo Qkw Qhl.
Import Qjp QgX Qkb QcV Qi6.

Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS QkN.

Import QsT QagO Qi8.
Import Qdt QTK QIq.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QsK.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qpd QH1.
Import QfT QJL Qrs.
Import QKb QJX.
Import QKF Qi4 QCq QKB Qg0.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qeb.
Import QN6 QNZ Qlz.
Import QwG QeQ.
Import QlT QOP QNT QOE Qjz.
Import Q41 QJc Qe9 QPo.
Import QRK QL5.
Import Q75.
Import Q8i Q7H.
Import Qg4 QdT.
Import Q4y Q2T.
Import Qeg QBI QAS Qa9.
Import Q76.
Import Qaok QaoH Qaol QLm Qame.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QRS.
Import QarM Qaqy Q1d Qnr QapI QjC.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD QND QFu.
Import QsE Qvw QaQ QcQ QEE.
Import QpK Qr6 QhR QcJ QjX.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QpA.
Import QalK.
Import QI1 QIr Ql7 QGD QAk Qi0.
Import QLT Qhq QQQ Qar8.
Import QamK.
Import QMu.

Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.

Import Qmn Qvu Qcm Qcn QeV.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv QwM Qd7 Qeq QgK QgN QgT QdP QK3.
Import Qlt Qjt Qa4 QpW QEU.
Import QsB Qr4 QeR QbC.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkn QhA Qaiu.
Import QoT Qex QLC.
Import Qro Qiy Qdm QeB.
Import QoS Qp7 Qx5.
Import QNx Qhf Qul.
Import QSP Qbn.
Import QyR QGJ QaY Qfs QeF QfY QfM.
Import Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import Qbm QeD Qao Qa1 Qag QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0.
Import QbR Qab QcG QdH Qdn QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB QdU Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr QaA Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN Qaz QeG Qev Qcb Qd3 QdE.
Import Qe3 QaE Qbj Qcr QcU QaX QeE QgC QbI QbU.
Import Qbd QeS Qdu QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qgh QWF QXl QqM QPp QUy.
Import QWG Qqq Qbh QQb QPJ Qy0 Qsl Qg2.
Import QNv QL7 QLv QL8 QX0 QWH QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 QbD Qrm QuR Qko.
Import Qhj QaZ Qo5 Qrr QmY.
Import Qlm Qqg QrZ Qce Qu1 Qk3 QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN Qca QaW Qqu.
Import Qkl Qbg QvD Qwq Qi7 Qwi Qeh QyI.
Import Quo QzH Qhb QAa QfA QmO QzV Qsf.
Import QuH QpV QzW QmN.

Import QYD QalA.
Import QuU QamH QalX Qamt QZV QadZ.


Import Qac7 Q21.

Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5.
Import QxK Qaad Qbl.
Import Q3V Q9k Qcg.

Import QRm QEK.
Import Qbx Qgc Q2n Q2b Qba.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow Qcq.
Import QjU Qaom Qane.

Import QapN QSl.

Import QP5.
Import QaR QcY QaT Qbf QgD.
Import Qoz QbA QbF QaqT Qku.
Import QaqV.
Import Q3B Qaqz Qaf Qaa.
Import Qari Qarj Qafq QwA Qjf.
Import QarQ QarR QaqU Qp6.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 QjJ.
Import QkP Qasd.
Import QaqA.

Import QasW QaK.
Import Qaty Qmq QdF QiR.
Import Qatz.

Import QEg QanQ QamL.
Import QU QaU Qat QgV Qau Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qaw Qa3 QY Qh6 QD4 Qgn QaD Qa2 Qac QbL Qbw QaH Qam Qar QaJ Qad Qbe QaS Qd4 Qb2.
Import Qajv QIB QsN QbP Qey QhL Qi5.
Import QafW Qct.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qpy Qqr Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QkH QalC Qmg QanC QqL Qm6 QcP.
Import Qb1 Qyo Qnc QKt Qaj.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QgM QhW QD3 QDE Qef.
Import Qar9 QJu QIH QjA Qasu Qmz QrH.
Import Qp9.
Import Qh3 QGn.
Open Scope N_scope.
Import Quz Qke QJI QpO.
Local Opaque guest_table guestAst evaluate.

 
Theorem setter_rj {F}(en z o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first owner row r hp key value ret:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->
List.In row(owner_rows owner) ->gas_cell en(owner_record owner bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row en hp r ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox) RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(owning_supported_set en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)
as(stop & target & Hs & Span & _ & _ & _ & ROz & KeepO).
pose proof(reusable_set_high en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n heap_limit)with scratchStart in HighL.
destruct(setter_layout_globals en z hp ret Men Hp Al Lim Run)as(Gl & _).
pose proof Lx as(Sx & Px & _).
destruct(executing_scratch_ptr en ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory z a=memory en a)
by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r0 /\pair_packet en p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp en ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys setter_layout_keys List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists stop;split;[exact Hs|unfold heap_ptr_at in Hp,H1;rewrite Hp in H1;injection H1 as <-;lia].
+ intros a A;destruct(active_cell_shape_hp en ev rec hp0 a(full_pair en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp0 a(full_pair en ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.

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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad.
Import QaW Qc6 Qqu Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qi7 Qwi Qah ProtectedGlobal QaX Qeh Qb2.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qac Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc QJy Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qbx QaA QfB QhH QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8 Qg2.
Import Qaz Qi5 QZV QalW Qsl QhL Qast.
Import QamI Qg0.

 



Import QpE.
 



Import QJd Qand.
 
Theorem warm_address_rj2 {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr ret:
nested_frames root stack((ev,rec)::tail) ->frame_record ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:supported_set_key tab(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))addr hp(table_bytes r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(setter_rj en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
N Ien RMen Men(or_introl eq_refl)S152(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(runtime_supported_set en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop & target & _ & _ & _ & _ & _ & RMfin & _).
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first(table_address r)addr(n2w 1)rv RMen
(read_indexes_state_frame s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(rj_frame fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(runtime_msg_state_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(read_indexes_state_frame fin t _ _ FrT Ifn).
Qed.

 
Theorem warm_after_charge_rj2 {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r hp addr c ret:
nested_frames root stack((ev,rec)::tail) ->frame_record ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u /\runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\read_indexes u bs tx).
{ destruct G as(G1 & G2 & G3);split;[exact(rj_frame u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split];
[exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(read_indexes_state_frame u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_address_rj2 en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(read_indexes_state_frame s en _ _ eq_refl Idx)WCall)as(I1 & I2 & I3).
split;[exact(rj_frame fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split];
[exact(runtime_msg_state_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(read_indexes_state_frame fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Ix(conj RM Idx)).
Qed.
End Qark.

Module Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import SourceSemantics.
Import QJx Qb7 Qic Qcc QcO QhX QkX Qhc.
Import QO6.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qr3.
Import Qta.
Import QCp QqK Qec QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QBH QA2 QhV.
Import Qks.
Import Qdl QCd.
Import QEa Qvp.
Import QoN.



Import Qow Qcl Qyv QmZ.
Import QSG.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW Qho.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QaaM Qad4.

Import QUf.
Import Qfx Qhr.


Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import Ql8.
Import Qxq QwD.

Import Qqy Qqk.


Import QnD Qqo.
Import QaaN Qff Qs2 Qrc.
Import QpR Qbk.
Import Qakx QanB.
Import QZx.
Import QHq.
Import Qq8 QgE Qm4.
Import QfS Qfo Qkw Qhl.
Import Qjp QgX Qkb QcV Qi6.

Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS QkN.

Import QsT QagO Qi8.
Import Qdt QTK QIq.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QsK.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qpd QH1.
Import QfT QJL Qrs.
Import QKb QJX.
Import QKF Qi4 QCq QKB.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qeb.
Import QN6 QNZ Qlz.
Import QeQ.
Import QlT QOP QNT QOE Qjz.
Import Q41 Qe9 QPo.
Import QRK QL5.
Import Q75.
Import Q8i Q7H.
Import Qg4 QdT.
Import Q4y Q2T.
Import Qeg QBI QAS Qa9.
Import Q76.
Import Qaok QaoH Qaol QLm Qame.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QRS.
Import QarM Qaqy Q1d Qnr QapI.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD QND QFu.
Import QsE Qvw QaQ QcQ QEE.
Import QpK Qr6 QhR QcJ QjX.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QpA.
Import QalK.
Import QI1 QIr Ql7 QGD QAk Qi0.
Import QLT Qhq QQQ Qar8.
Import QamK.
Import QMu.

Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.

Import Qmn Qvu Qcm Qcn QeV.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv QwM Qd7 Qeq QgK QgN QgT QdP QK3.
Import Qlt Qjt Qa4 QpW QEU.
Import QsB Qr4 QeR QbC.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkn QhA Qaiu.
Import QoT Qex QLC.
Import Qro Qiy Qdm QeB.
Import QoS Qp7 Qx5.
Import QNx Qhf Qul.
Import QSP.
Import QyR QGJ QaY Qfs QeF QfY QfM.
Import Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import Qbm QeD Qao Qa1 Qag QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0.
Import QbR Qab QcG QdH Qdn QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB QdU Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN QeG Qev Qcb Qd3 QdE.
Import Qe3 QaE Qbj Qcr QcU QaX QeE QgC QbI QbU.
Import Qbd QeS Qdu QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK QWF QXl QqM QPp QUy.
Import QWG Qqq Qbh QQb QPJ Qy0.
Import QNv QLv QX0 QWH QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 QbD Qrm QuR Qko.
Import Qhj QaZ Qo5 Qrr QmY.
Import Qlm Qqg QrZ Qce Qu1 Qk3 QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN QaW Qqu.
Import Qkl Qbg QvD Qwq Qi7 Qwi Qeh QyI.
Import Quo QzH Qhb QAa QfA QmO QzV Qsf.
Import QuH QpV QzW QmN.

Import QYD QalA.
Import QuU QamH QalX Qamt QadZ.


Import Qac7 Q21.

Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5.
Import QxK Qaad Qbl.
Import Q9k.

Import QRm QEK.
Import Qgc Q2n Qba.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow.
Import QjU Qaom Qane.

Import QapN QSl.

Import QP5.
Import QaR QcY QaT Qbf.
Import Qoz QbA QbF QaqT Qku.
Import QaqV.
Import Q3B Qaqz Qaf Qaa.
Import Qari Qarj Qafq QwA Qjf.
Import QarQ QarR QaqU Qp6.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav QjJ.
Import QkP Qasd.
Import QaqA.

Import QasW.
Import Qaty Qmq QdF QiR.
Import Qatz.

Import QanQ QamL.
Import QU QaU Qat QgV Qau Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qa3 QY Qh6 QD4 Qgn Qa2 Qac QbL Qbw QaH Qad Qbe QaS Qb2.
Import Qajv QIB QsN QbP Qey.
Import QafW.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QkH QalC QanC Qm6 QcP.
Import Qb1 Qyo Qnc QKt.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QhW QD3 QDE Qef.
Import Qar9 QJu QIH Qasu Qmz QrH.
Import Qp9.
Import Qh3.
Import Quz Qke QJI.
Import QwG QJc QJy Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import QaA QfB QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8 Qg2.
Import Qaz Qi5 QZV QalW Qsl QhL Qast.
Import QamI Qg0.
Import QpE.
Import QJd Qand.
Import Qark QpO QqL QEg.
Import QV7 QjA QYO QgM Qmg QSj QtG QzQ Qgh Qc5 Qbx Qcj QeT QjC Qqr Qpy QhH Qiu QiK Qzn QGn Qct.


Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition bal_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition bal_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition bal_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_balance) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:function_body guestFn_op_balance=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]bal_tail))))).
Proof. reflexivity. Qed.



 
Lemma dec_step {F} root(start s t:state 64 F)key sh f es q r:
reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
exists b ls rt r0 z,QJ.entry_call s f es b ls rt /\reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\finish_or_error r0 /\
((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\
exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\state_frame t=state_frame last) \/
(exists tag ex,r0=Some(Exception tag ex) /\r=r0 /\state_frame t=state_frame z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as <- <-;exists last;split;reflexivity.
- injection E as <- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.

Lemma seq_step {F} root(start s t:state 64 F)p q r:
reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) ->
(exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u /\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as <- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.

Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.

 
Definition bal_inv {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x /\
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first.

Lemma has_word_set_same {F}(s z:state 64 F)k v:has_word(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma has_word_set_other {F}(s z:state 64 F)k k' v w:k<>k' ->has_word s k' w ->has_word(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.

Lemma bal_pop_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_mask_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_inv_data {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N & Ix & LF & LH);split;[exact N|split;[exact(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma bal_inv_frame {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
state_frame y=state_frame x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply bal_inv_data;[unfold memory_globals;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma bal_access_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(proj1(proj2(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.

 
Lemma bal_warm_step {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
read_indexes t bs tx /\locals t=locals s.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_after_charge_rj2 en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(runtime_msg_state_frame z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(read_indexes_state_frame z t _ _ Ft I3)|exact Loc]]].
Qed.

Lemma bal_warm_stops {F}(s t:state 64 F)o:mapped s ->evaluate(bal_warm,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn bal_warm=true)by(vm_compute;reflexivity).
exact(evm_free_sound(bal_warm,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

 
Theorem account_tail_rj input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
reached QG.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first bal_charge 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first bal_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition hash_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_extcodehash) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:function_body guestFn_op_extcodehash=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:checked_effects(effect_function stack_effect 3)bal_tail=true /\checked_effects(effect_function stack_effect 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem extcodehash_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_op_extcodehash)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_op_extcodehash,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(account_tail_rj input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodehash_shape(proj2 account_tails_checked)).
Qed.

 
Theorem balance_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_op_balance)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_op_balance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\checked_effects(effect_function stack_effect 3)bal_tail=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ct & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first bal_charge 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first bal_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first bal_tail 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

 



 



 



 
End Qpu.

Module QMj.
Import Qag.
Import QaK.
Import Qa4.
Import QbO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaT Qaq QQ Qct.
Import QJ.
Open Scope N_scope.
Import QaF QaN Qee QaT.
Import Ast.
Import QN QT.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QaeF.
Import QrS QbzG QSj QOz.
Import panLang.
Import Qao Qjt QfD QeK Qiu QiK QCa QjC.
Import ListNotations.

Definition operand_untouched (ev a:word 64):=
a<>(ev+n2w 16)%w /\w2n a+8<=w2n ev+240.

Lemma operand_words {F}(s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
globals z=globals s /\forall a,operand_untouched ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock s))in *.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) QCa.stack_lookup Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ev Read Run)as(G & _ & W).
split;[exact G|intros a(Ne & _);exact(W a Ne)].
+ pose proof(pop_exception_memory en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Run). }
assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes en z ev v(proj1 M)Ev ltac:(lia)Run)as(G & W).
split;[exact G|intros a(_ & Lo);apply W;now left].
Qed.

Import Qer Q6d Q6u QsE Qyo Qdm QiD Qcq Qac.
Lemma early_unchanged {F}(s z:state 64 F)(op:word 8)r:
early_dispatch_exit s op ->mapped s ->
evaluate(dispatcher,dispatch_entry s(w2w op))=(r,z) ->finish_or_error r ->
state_frame z=state_frame s.
Proof.
intros[(Pop & Zero)|(Byte & owner & message & flag & Static)] M Run Good.
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)).
Qed.

Lemma early_bank {F}(s t:state 64 F) ev rec(op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(early_unchanged s z op r Early M Run Good)as Eq.
split;[exact(executing_stack_data s z ev rec(f_equal (@memory_globals F)Eq)L)|].
intros a _;now rewrite(f_equal (@memory 64 F)Eq:memory z=memory s).
Qed.

Lemma early_buffer {F}(s t:state 64 F) ev rec(op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->placed_frame_buffer t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(buffered_frame_transfer s z ev rec(early_unchanged s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.

Theorem short_keeps_headers {F}(s t:state 64 F)ev rec(op:word 8):
(early_dispatch_exit s op \/short_stack_at s op) ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall key,List.In key QaeF.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,operand_untouched ev a ->handler_outside ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\globals x=globals s /\
forall a,operand_untouched ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e & Active & Short)].
{ pose proof(early_unchanged s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal (@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal (@memory 64 F)Eq).
split;[apply(swap_catalog_data s s z ev rec (f_equal (@memory_globals F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl))) Run Good).
- intros x y E (C & G & W);split;[exact(swap_catalog_data s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & G & W) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ destruct(operand_words x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K & Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(_ & G & Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev & Cur & Empty & _) & _) & G & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v QaeF.rollback_counter_keys ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fr Gap Arg Body)as(K & Keep2).
split.
+ intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+ intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End QMj.

Module QFl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qht QdZ Qel QaW QI6 Qre QpJ Qaq QaE QbC QQ QbO Qea Qct Qaf QJ Qac Qag QaMA QN Qxl Qad Qbk.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Lemma stack_phrase_counters {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Static M Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
- intros site f args Checked Here x p ls rt o z At P0 (vs & _ & L & _) Call End;pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f (effect_member f Checked))as K.
exact(eq_trans(preserves_key_sound key 7 f K vs p ls rt L (set_locals ls(dec_clock x)) z o C Call) P0).
Qed.

Lemma rows_heap_step {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->table_heap_frame x y hp stop ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros (prior & (rn & State) & Fl) Frame Keys Before After.
assert(R0:rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior)
by(exists rn,L;exact State).
destruct(rollback_live_p_heap x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R0 Frame
(Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) (Keys _ (or_intror(or_intror(or_introl eq_refl)))) Before After)
as(ry & Ly & N & Cap & Dir & Hist & Ry & Oy & _).
destruct State as(_ & _ & _ & _ & R & _ & E & Cv).
destruct Frame as[H Pt Al Span Bs Ts Dom Byt Keep].
destruct(below_hp_frame x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(_ & Ey).
exists prior;split;[exists ry;exact(conj N(conj Cap(conj Dir(conj Hist(conj Ry(conj Oy(conj Ey Cv)))))))|exact Fl].
Qed.

Lemma rows_frame_step {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame y=state_frame x ->
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Fr Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
assert(G:globals y=globals x)by exact(f_equal (@globals 64 _) Fr).
refine(rows_heap_step x y hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact(f_equal (@memaddrs 64 _) Fr)|exact(f_equal (@be 64 _) Fr)|].
intros a End;exact(f_equal(fun z=>memory z a) Fr).
- intros;now rewrite G.
Qed.

Lemma rows_stack_step {F} stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Static M Fr St Run Flow Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _
(stack_phrase_counters stmt s t fuel r Static M Run Flow) Before After).
constructor;[exact H|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End QFl.

Module QVW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QMj QFl QpJ QZ Qaq QaK QaE Qa4 QQ QSj QdS QJ Qac QN Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition operand_heap {F}(s t:state 64 F):=
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.

Lemma operand_heap_frame {F}(s t u:state 64 F):
state_frame u=state_frame t ->operand_heap s t ->operand_heap s u.
Proof.
intros Eq(G & D & B & W).
split;[exact(eq_trans(f_equal (@globals 64 _) Eq)G)|].
split;[exact(eq_trans(f_equal (@memaddrs 64 _) Eq)D)|].
split;[exact(eq_trans(f_equal (@be 64 _) Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.

Lemma binding_heap {F}(s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
operand_heap s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(operand_words s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite frame_slot_offset in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma reader_heap {F}(s:state 64 F)f args p ls rt r z:
arithmetic_reader 5 f=true ->mapped s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
operand_heap s z.
Proof.
intros Ar M Entry Run.
destruct(reader_keep s z _ _ p ls rt _ Ar (proj1 M) Entry Run)as(Mz & Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.

Lemma operand_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After (G & D & B & W) Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End QVW.

Module Q4O.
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
Import QMj QY QZ Qaq QbO QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.


Definition meter_cells {F}(s t:state 64 F) ev:=
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.

Lemma meter_operand {F}(s t:state 64 F)ev:
frame_record ev ->(forall a,operand_untouched ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End Q4O.

Module Q0k.
Import QVW.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa Qbl QjA.

Import Qcq QbMp QgD QdS QjC QYO QiK.
Import Q4O QMj.
Lemma bal_pop_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(binding_heap s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
split;[|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]].
2:{ exact(buffer_data_transfer s t ev (eq_trans (f_equal (@memory_globals _)Ft) Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_access_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_reader_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev) f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_mask_buffer_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(binding_heap s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Q0k.

Module QaA6.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Definition warm_charge_site(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.

Definition warm_local (ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].

Lemma warm_charge_arenas {F}(s u:state 64 F) lower ck:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from QG.entry_call s lower ->
saved_pair_words QG.entry_call s lower ->
reached QG.entry_call s (warm_local ck) u ->lower<=clock u ->guest_arenas u.
Proof.
intros M Base U P Site Time.
refine(paired_source_arena warm_charge_site s u (warm_local ck) lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Import Qcq Qbst QgD QcOK.
Lemma warm_post {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:
frame_record ev ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n heap_limit<=w2n w ->memory t w=memory s w) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n heap_limit<=w2n w ->memory x w=memory s w) /\(placed_frame_buffer s ev ->placed_frame_buffer x ev) /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y Eq (A & High & Buf & B).
pose proof(f_equal (@memory_globals _)Eq)as G;pose proof(f_equal (@memaddrs 64 _)Eq)as D;pose proof(f_equal (@be 64 _)Eq)as E.
exact(conj(message_setup_same x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A)
(conj(fun w L=>eq_trans(f_equal (fun z=>memory z w) Eq)(High w L))(conj(fun b=>buffer_data_transfer x y ev G (Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Move s en eq_refl(conj Setup (conj (fun _ _=>eq_refl)(conj (fun b=>b) Ix))))as(Live & _ & Buf & Ready & Order).
assert(S:supported_warm_entry en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp & _ & _ & _ & Hp & _) & _);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(warm_account_setup en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(warm_account_high en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>warm_account_buffer en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall (Buf b))|].
split;[exact(proj1(warm_address_lookup_indexes en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready (or_introl(conj Hi Fit)) eq_refl S WCall))|].
exact(warm_address_handle_order en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Setup (conj (fun _ _=>eq_refl)(conj (fun b=>b) Ix))).
Qed.

Import Qbh QhL QzQ Qg2 Qb2 QdR Qark Qar.
Lemma balance_warm_reads {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
guest_arenas s ->mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
locals t=locals s /\guest_arenas t /\(forall i,i<280 ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) /\exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(executing_scratch_ptr s ev rec(proj1(proj1 Ix)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(warm_after_charge_rj2 en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact Loc|].
pose proof(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(message_setup_same s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(warm_post en z ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl) Hi Fit eq_refl eq_refl Body)as(Sz & High & Buf & Hz).
split;[exact(proj1(message_setup_same z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft) Sz))|].
split.
{ intros i Small;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;lia. }
split;[intros b0;exact(buffer_data_transfer z t ev (f_equal (@memory_globals _)Ft)(Buf b0))|].
destruct Sz as(_ & _ & St & _ & aa & ak & Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(linked_frame_transfer z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft (conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft)).
Qed.
End QaA6.

Module Qavw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import SourceSemantics.
Import QJx Qb7 Qic Qcc QcO QhX QkX Qhc.
Import QO6.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qr3.
Import Qta.
Import QCp QqK Qec QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QBH QA2 QhV.
Import Qks.
Import Qdl QCd.
Import QEa Qvp.
Import QoN.



Import Qow Qcl Qyv QmZ.
Import QSG.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW Qho.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QaaM Qad4.

Import QUf.
Import Qfx Qhr.


Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import Ql8.
Import Qxq QwD.

Import Qqy Qqk.


Import QnD Qqo.
Import QaaN Qff Qs2 Qrc.
Import QpR Qbk.
Import Qakx QanB.
Import QZx.
Import QHq.
Import Qq8 QgE Qm4.
Import QfS Qfo Qkw Qhl.
Import Qjp QgX Qkb QcV Qi6.

Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS QkN.

Import QsT QagO Qi8.
Import Qdt QTK QIq.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QsK.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qpd QH1.
Import QfT QJL Qrs.
Import QKb QJX.
Import QKF Qi4 QCq QKB.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qeb.
Import QN6 QNZ Qlz.
Import QeQ.
Import QlT QOP QNT QOE Qjz.
Import Q41 Qe9 QPo.
Import QRK QL5.
Import Q75.
Import Q8i Q7H.
Import Qg4 QdT.
Import Q4y Q2T.
Import Qeg QBI QAS Qa9.
Import Q76.
Import Qaok QaoH Qaol QLm Qame.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QRS.
Import QarM Qaqy Q1d Qnr QapI QjC.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD QND QFu.
Import QsE Qvw QaQ QcQ QEE.
Import QpK Qr6 QhR QcJ QjX.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QpA.
Import QalK.
Import QI1 QIr Ql7 QGD QAk Qi0.
Import QLT Qhq QQQ Qar8.
Import QamK.
Import QMu.

Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.

Import Qmn Qvu Qcm Qcn QeV.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv QwM Qd7 Qeq QgK QgN QgT QdP QK3.
Import Qlt Qjt Qa4 QpW QEU.
Import QsB Qr4 QeR QbC.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkn QhA Qaiu.
Import QoT Qex QLC.
Import Qro Qiy Qdm QeB.
Import QoS Qp7 Qx5.
Import QNx Qhf Qul.
Import QSP.
Import QyR QGJ QaY Qfs QeF QfY QfM.
Import Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qbr Qe7.
Import Qbm QeD Qao Qa1 Qag QbH.
Import QaV QcA QeA Qfb QcI QdY Qbq Qa0.
Import QbR Qab QcG QdH Qdn QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB QdU Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN QeG Qev Qcb Qd3 QdE.
Import Qe3 QaE Qbj Qcr QcU QaX QeE QgC QbI QbU.
Import Qbd QeS Qdu QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 QGz Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK Qgh QWF QXl QqM QPp QUy.
Import QWG Qqq QQb QPJ Qy0.
Import QNv QLv QX0 QWH QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 QbD Qrm QuR Qko.
Import Qhj QaZ Qo5 Qrr QmY.
Import Qlm Qqg QrZ Qce Qu1 Qk3 QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN QaW Qqu.
Import Qkl Qbg QvD Qwq Qi7 Qwi Qeh QyI.
Import Quo QzH Qhb QAa QfA QmO QzV Qsf.
Import QuH QpV QzW QmN.

Import QYD QalA.
Import QuU QamH QalX Qamt QadZ.


Import Qac7 Q21.

Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5.
Import QxK Qaad Qbl.
Import Q9k.

Import QRm QEK.
Import Qgc Q2n Qba.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow.
Import QjU Qaom Qane.

Import QapN QSl.

Import QP5.
Import QaR QcY QaT Qbf.
Import Qoz QbA QbF QaqT Qku.
Import QaqV.
Import Q3B Qaqz Qaf Qaa.
Import Qari Qarj Qafq QwA Qjf.
Import QarQ QarR QaqU Qp6.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav Qc5 QjJ.
Import QkP Qasd.
Import QaqA.

Import QasW.
Import Qaty Qmq QdF QiR.
Import Qatz.

Import QEg QanQ QamL.
Import QU QaU Qat QgV Qau Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qa3 QY Qh6 QD4 Qgn Qa2 Qac QbL Qbw Qad Qbe QaS Qb2.
Import Qajv QIB QsN QbP Qey.
Import QafW Qct.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qpy Qqr Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QkH QalC Qmg QanC QqL Qm6 QcP.
Import Qb1 Qyo Qnc QKt.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QgM QhW QD3 QDE Qef.
Import Qar9 QJu QIH QjA Qasu Qmz QrH.
Import Qp9.
Import Qh3 QGn.
Import Quz Qke QJI QpO.
Import QwG QJc QJy Qd4 Qaw QaJ Qcg Qar Qam Qbn Qca QaK.
Import Qbx QaA QfB QhH QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8.
Import Qaz Qi5 QZV QalW QhL Qast.
Import QamI Qg0.
Import QpE.
Import QJd Qand.
Import Qbh QX7 Qg2 Q5I QaH.
Import Qsl Qaxg.

Open Scope N_scope.
Import Qark QX7.
Local Opaque guest_table guestAst evaluate.

 
Lemma owning_storage_key_frame {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):
let buf:=block_key_address bs in
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros buf (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len Key Seg);unfold segment_apart in Away;apply W;lia.
Qed.

 
Theorem rj_buf_write {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
let buf:=block_key_address bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx & (owns & Rt & Res) & Ox) RM Lo End Gl D B W.
split;[|exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & Fence & MsgFit & First & _).
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(owning_storage_key_frame s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx & Px & _).
destruct(executing_scratch_ptr s ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n heap_limit);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory t a=memory s a)
by(intros b len a _ Mb(Cw & _);apply Above;lia).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r0 /\pair_packet s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair s ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell s p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp s ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(xinv_high_update s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold heap_ptr_at in *;now rewrite Gl|lia].
+ intros a A;destruct(active_cell_shape_hp s ev rec hp0 a(full_pair s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved s ev rec hp0 a(full_pair s ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell s p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Import QRD Qaxg.
Local Opaque guest_table guestAst evaluate.

 
Theorem rj_read_mark {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first row name key item hp:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
leaf_table_slot s tx(record_offset row)(table_address item) ->heap_ptr_at s hp ->truncate_row s hp item ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx(table_address item)key(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
pose proof(setter_rj en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
N(rj_frame s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Me Member Field(truncate_row_frame s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(rj_frame fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.

 
Theorem rj_code_mark {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp & item & Ptr & Slot & Row & Size & Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(rj_read_mark s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp
N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.

 
Theorem rj_get_code {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ret:
let buf:=block_key_address bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(rj_inv_data o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(rj_inv_data o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
assert(Rentry:R entry)by(eapply(runtime_msg_state_frame en entry);[reflexivity|exact Re]).
destruct(rj_buf_write entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N
(rj_frame en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz & Rz).
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(rj_code_mark u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N
(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(rj_inv_data o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End Qavw.

Module QaY3.
Import Qbd Q12 Qaw Qam.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qcc Qb7 Qic.
Import QfF.
Import Qco.
Import QFH Qbv2.
Import QaOa.
Import QGJ Qaw.
Import Qys QoA Qhy.
Import Qe4 Qfk Q4I Qam.
Import QFw.
Import Qali QanP.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QhL QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Qbiq QX0 QWH.
Import Base.
Import QJx Qb7 QT Qah QaV Qbb Qic Qbr Qcc QcO Qaf QJ QhX QN QG QkX Qhc.
Import QO6.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qaon Qav Qap Qak QHp QbQ Qey Qaa Qha Qmk Qbk.

Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU QZ QY.
Import QcH Qe9 Qft Qgi QhE Quq QcU.
Import QcV Qfd Qcs QaC Qm2 QmH QcF QeQ.
Import Qbx QaA QeY Qat Qqc Qi8.
Import Qj3 Qei QbI Qah QqC.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import panSem.
Import Qbh Qar QaJ QaS.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qb8 Qa3.
Import Qbd Qbw Qaz.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QqM QvD Qwq Qef Qc5 Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qan Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qb8 Qalg QbL QL5 Qeh Qa2 QaX.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp Qke QeQ QeE.
Import Qpt.
Import Qy0.

Import Qa3 QY QZ QaD Qat Qam Qar Qad QaS Qb2.
Import QJd.
Import Qdu QaA Qb7 QT QU QL7 QLv Qgn QQ Qp3 QGz Qab Qg2 Qhy QJ Qac QN QaJ QNv Qae.
Import Qj3.
Import Qaw Qg0 Qbe.
Import QoA.
Import QamG.
Import Qapq Qbh Qgh QaH Qqq QbE Qaq.
Import QD4 QakQ.
Import QkB QalB Qalh.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QFw QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk Qg2 Qgn QLv QNv.

Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qb5 Qr3.
Import Qfc Qpx Qta QcY.
Import QCp QqK Qec QeW.
Import Qp4 Qc7.
Import QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS Qi2.
Import ProtectedGlobal QeN QBH QA2 QhV.
Import Qks QjJ.
Import Qdl QCd.
Import QEa Qvp QaT.
Import QpW QoN.
Import QaR Qcn QeV Qbs Qaf QG.
Import Qak Qao.
Import Qbo QbK Qbt Qan.
Import QeB Qr4 Qow Qcl Qyv QmZ.
Import Qox QSG QFQ.
Import QhI Qca QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF7 QMn QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW QdT Qho Qg4.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QAk QaaM Qad4.

Import QUf QcQ Qbz.
Import Qb4 QaE Qfx Qab Qbd Qg2 Qhr.
Import Qbh Qb8 Qcr QaX.
Import Qeh.
Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import QLT Ql8 Qbf QaP.
Import Qpg Qxq QwD.
Import Qp9.
Import Qqy Qqk.
Import QpQ.
Import Qi7 Qhe QaW QbE QbM.
Import QnD Qhb Qqo QLC Qag QJ.
Import QaaN Qjt Qff Qs2 QfD Qex Qa4 QZ1 QsB Qah Qrc Qcm.
Import QpR Qbk.
Import Qakx QanB QbS.
Import QZx.
Import QHq QaQ.
Import QaF QaN Qq8 QgE QdD Qm4 Qfv.
Import QfS Qfo Qkw Qba QaZ Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN.
Import Qpd.
Import QsT QagO Qi8.
Import Qsy Qdt QTK QIq Qcz.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QI1 Qi0 Ql7 Qhf QQQ Qih QsK.
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.
Import QQ.
Import Qay Qae.
Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qaw Qa3 QY Qh6 QD4 Qgn QaD Qa2 Qac QbL Qbw QaH Qam Qar QaJ Qad Qbe QaS Qd4 Qb2.
Import Qajv QIB QsN QbP Qey QhL Qi5.

Open Scope N_scope.
Import QanP Qbiq QaXw QGZ QkH QcP.

Local Opaque guest_table guestAst evaluate.

 
Theorem scoped_witness_read_indexes input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->read_indexes en bs tx ->linked_code_cache en tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
runtime_message_tables last bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
split.
- apply(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact(linked_cache_block_words en last hp next bs tx buf Cache Hp H (proj1 Span) ltac:(lia) Bbuf ltac:(lia) Dom Byte Old)|exact(read_indexes_block_words en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H (proj1 Span) Dom Byte Old)].
Qed.

 
Theorem scoped_high_prestate input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->read_indexes st bs tx ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq Idx))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(high_block_read_mark en fin bs pl rows n bo arr tx log builder msg fence first target v Re(block_index_frame st en bs Entry (proj2 Idx)) High Fit Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry (proj1 Idx)) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(scoped_witness_read_indexes input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.reached_trans _ _ _ _ _ _ At0 AtW)U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.

Import Qdu QGz.
 
Theorem scoped_optional_high input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account_optional)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock result ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx buf ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
runtime_message_tables result bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache result tx buf /\read_indexes result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A & B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(returning_sequence(mark_read_call 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached QG.entry_call start(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(function_body guestFn_get_account_optional)ex(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:state_frame mark=state_frame ex)by reflexivity.
assert(Ca:linked_code_cache after tx buf).
{ exact(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(high_account_read_mark mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(account_reads_frame ex mark tx Entry A) High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_block_index mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(block_index_frame ex mark _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(high_account_read_mark m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_reads_frame after m tx Fm Aa) High Fit M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_block_index m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(block_index_frame after m _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(scoped_high_prestate input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.reached_trans _ _ _ _ _ _ At Where) U P Rz (conj Az Bz) Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 High Fit Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.

Import Qbk Qbh QQb QaOa.
 
Theorem getter_keeps_cache input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(linked_cache_state_frame u v _ _ E Cu)|exact(read_indexes_state_frame u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re & Ce & Ie)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(scoped_optional_high input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QaY3.

Module QaEo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJx Qb7 QT Qah QaV Qbb Qic Qbr Qcc QcO Qaf QJ QhX QN QG QkX Qhc.
Import QO6.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.


Import Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qoi.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww.
Import Qanb.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qau Qao Qa1 Qag QQ.
Import Qaa QbH QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ Qap Qdc.
Import QcL QhR QcW QdU Qbr QaV QdW Qbm QaA.
Import Qbgt Q09 Q8l QMy Qvw QaT QsX Qc0.
Import Qcb.

Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=
if tail_marker p then [] else
match p with
| panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b
| panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b
| panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| panLang.Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition ext_head_suffix(p:prog 64):bool:=
match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.

Local Example ext_after_initialization:
forallb(cut_entry tail_marker ext_head_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker ext_head_suffix before_name QG.entry_call=true /\
before_cut tail_marker ext_head_suffix before_name(function_body guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qah.entry_ok forallb.
Local Opaque evaluate guestAst guest_table.

 
Theorem ext_storage_key input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)s ->
reached(function_body guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QaEo.

Module QWp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import SourceSemantics.
Import QJx Qb7 Qic Qcc QcO QhX QkX Qhc.
Import QO6.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qr3.
Import Qta.
Import QCp QqK Qec QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QBH QA2 QhV.
Import Qks.
Import Qdl QCd.
Import QEa Qvp.
Import QoN.



Import Qow Qcl Qyv QmZ.
Import QSG.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW Qho.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QaaM Qad4.

Import QUf.
Import Qfx Qhr.


Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import Ql8.
Import Qxq QwD.

Import Qqy Qqk.


Import QnD Qqo.
Import QaaN Qff Qs2 Qrc.
Import QpR.
Import Qakx QanB.
Import QZx.
Import QHq.
Import Qq8 QgE Qm4.
Import QfS Qfo Qkw Qhl.
Import Qjp QgX Qkb QcV Qi6.

Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS QkN.

Import QsT QagO Qi8.
Import Qdt QTK QIq.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QsK.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qpd QH1.
Import QfT QJL Qrs.
Import QKb QJX.
Import QKF Qi4 QCq QKB.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qeb.
Import QN6 QNZ Qlz.
Import QeQ.
Import QlT QOP QNT QOE Qjz.
Import Q41 Qe9 QPo.
Import QRK QL5.
Import Q75.
Import Q8i Q7H.
Import Qg4 QdT.
Import Q4y Q2T.
Import Qeg QBI QAS Qa9.
Import Q76.
Import Qaok QaoH Qaol QLm Qame.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QRS.
Import QarM Qaqy Q1d Qnr QapI.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD QND QFu.
Import QsE QaQ QcQ QEE.
Import QpK Qr6 QcJ QjX.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QpA.
Import QalK.
Import QI1 QIr Ql7 QGD QAk Qi0.
Import QLT Qhq QQQ Qar8.
Import QamK.
Import QMu.

Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.

Import Qmn Qvu Qcm Qcn QeV.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv QwM Qd7 Qeq QgK QgN QgT QdP QK3.
Import Qlt Qjt Qa4 QpW QEU.
Import QsB Qr4 QeR QbC.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkn QhA Qaiu.
Import QoT Qex QLC.
Import Qro Qiy Qdm QeB.
Import QoS Qp7 Qx5.
Import QNx Qhf Qul.
Import QSP.
Import QyR QGJ QaY Qfs QeF QfY QfM.
Import Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qe7.
Import QeD Qao Qa1 Qag QbH.
Import QcA QeA Qfb QcI QdY Qbq Qa0.
Import QbR Qab QcG QdH Qdn QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qdc.
Import QeL Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr Qej Qgt Qgj Qf0 Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN QeG Qev Qd3 QdE.
Import Qe3 QaE Qbj Qcr QcU QaX QeE QgC QbI QbU.
Import QeS QbN Qfl Qb8 Qhn Qiq Qe6 Qcv QcC.
Import Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK QWF QXl QqM QPp QUy.
Import QWG Qqq QPJ Qy0.
Import QNv QLv QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 QbD Qrm QuR Qko.
Import Qhj QaZ Qo5 Qrr QmY.
Import Qlm Qqg QrZ Qce Qu1 Qk3 QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QbE QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN QaW Qqu.
Import Qkl Qbg QvD Qwq Qi7 Qwi Qeh QyI.
Import Quo QzH Qhb QAa QfA QmO QzV Qsf.
Import QuH QpV QzW QmN.

Import QYD QalA.
Import QuU QamH QalX Qamt QadZ.


Import Qac7 Q21.

Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5.
Import QxK Qaad Qbl.
Import Q9k.

Import QRm QEK.
Import Qgc Q2n Qba.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow.
Import QjU Qaom Qane.

Import QapN QSl.

Import QP5.
Import QaR QcY Qbf.
Import Qoz QbA QbF QaqT Qku.
Import QaqV.
Import Q3B Qaqz Qaf Qaa.
Import Qari Qarj Qafq QwA Qjf.
Import QarQ QarR QaqU Qp6.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav QjJ.
Import QkP Qasd.
Import QaqA.

Import QasW.
Import Qaty Qmq QdF QiR.
Import Qatz.

Import QanQ QamL.
Import QU QaU Qat QgV Qau Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qa3 QY Qh6 QD4 Qgn Qa2 Qac QbL Qbw Qad Qbe QaS Qb2.
Import Qajv QIB QsN QbP Qey.
Import QafW.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QalC QanC Qm6.
Import Qb1 Qyo Qnc QKt.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QhW QD3 QDE Qef.
Import Qar9 QJu QIH Qasu Qmz QrH.
Import Qp9.
Import Qh3.
Import Quz Qke QJI.
Import QwG QJc QJy Qd4 QaJ Qcg Qar Qbn Qca QaK.
Import QfB QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8.
Import Qaz Qi5 QZV QalW Qast.
Import QamI Qg0.
Import QpE.
Import QJd Qand.
Import QpO QqL QEg.
Import QV7 QjA QYO QgM Qmg QSj QtG QzQ Qgh Qc5 Qbx Qcj QeT QjC Qqr Qpy QhH Qiu QiK Qzn QGn Qct.
Import Qg2 Q5I.

Import Qark QX7.
Import QRD Qaxg.
Import Qbd Q12 Qaw Qam.
Import QFH QaH Qsl Qbv2.
Import QhL.
Import QX0 QWH.
Import QanP Qbiq QaXw QGZ QkH QcP.
Import Qdu QGz.
Import Qbk Qbh QQb QaOa.
Import QcL QhR QcW QdU Qbr QaV QdW Qbm QaA.
Import Qbgt Q09 Q8l QMy Qvw QaT QsX Qc0.
Import Qcb.

Import Qpu Qavw QaY3 QaEo.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem rj_ext_code_of input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_rj_k input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(rj_frame z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(rj_frame last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
pose proof(rj_frame u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(rj_get_code en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(rj_frame last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:checked_effects(effect_function stack_effect 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(checked_stack_keep u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N
(rj_frame z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.

Import Qark QalW QpE QamI.
Local Opaque guest_table guestAst evaluate.
 
Theorem warm_address_cache {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(linked_cache_state_frame fin t _ _ FrT Cf).
Qed.

 
Theorem warm_after_charge_cache {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first buf r addr c ret:
frame_record ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->linked_code_cache t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(linked_cache_state_frame u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_address_cache en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(linked_cache_state_frame fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact C.
Qed.

 
Lemma bal_warm_cache {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c buf:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->linked_code_cache s tx buf ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->linked_code_cache t tx buf.
Proof.
intros M(N & Ix & LF & LH)C Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_after_charge_cache en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_frame s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(linked_cache_state_frame z t _ _ Ft Cz).
Qed.

 
Theorem ext_tail_rj input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
storage_key_order bs tx ->
reached QG.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition size_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_extcodesize) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition size_charge:prog 64:=match site [nested;nested;nested](function_body guestFn_op_extcodesize) with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:function_body guestFn_op_extcodesize=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq size_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:checked_effects(effect_function stack_effect 3)size_tail=true /\checked_effects(effect_function stack_effect 2)size_charge=true /\
keeps_local(strlit "addr")size_charge=true /\keeps_local(strlit "c")size_charge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem extcodesize_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
storage_key_order bs tx ->
reached QG.entry_call start(function_body guestFn_op_extcodesize)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_op_extcodesize,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(ext_tail_rj input ctxt s0 k _ size_charge size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.

 



 
End QWp.

Module Qa1L.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QbDD QYk QWp.
Import Qcq.
Theorem buffered_code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
guest_arenas z /\(placed_frame_buffer en ev ->placed_frame_buffer z ev) /\exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena (N & J & LF & Ix & Handles) Key Hi Fit Run.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R & Cache & Ac & Bl).
pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D
(reached_trans _ _ _ _ _ _ Sys Site)U P (N.le_trans _ _ _ Time Ck) Sponge N J R Cache (conj Ac Bl) Order Key Hi Fit Run)as Jz.
pose proof(initialized_high_ext_read_indexes input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D
Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(reached_initialized_ext_setup input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site (reached_root _ _) U P Time Sponge Ix Order Key (or_introl(conj Hi Fit)) Fr Fr (N.le_refl _) Setup Handles Run)
as((Az & _ & St & _ & aa & ak & Lz) & Hz & Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.

Theorem code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(buffered_code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End Qa1L.

Module QaAK.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa Qbl QjA.

Import Q0k QaA6 QaHq Qpy QbC Qcj Qel Qea Qav QhL QcP QkH Qbh.

Lemma balance_post_frame {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
(exists a b,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->
exists a b,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a & b & B);exists a,b;exact(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.

Lemma balance_phrase {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
evaluate(stmt,x)=(r,y) ->launch_flow r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M (N & J & LF & LH) Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
split;[exact N|split;[exact(checked_stack_keep x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(linked_phrase_flow stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH) Run Good)).
Qed.

Import Qa1L.
Definition account_lookup_name (ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition account_lookup_body (ext:bool):=function_body(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition account_lookup_shape (ext:bool):=if ext then Comb[One;One] else One.
Theorem account_tail_reads input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & _)|(u1 & l1 & _ & S1 & M1 & B1 & _ & _ & _ & R1 & F1)];[exists a,b;exact Done|apply(balance_post_frame h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(balance_post_frame h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & _)|(u3 & l3 & c & S3 & M3 & B3 & _ & _ & Loc3 & R3 & F3)];[exists a,b;exact Done|apply(balance_post_frame h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exists a,b;exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(balance_post_frame h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(Post:exists a1 b1,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(account_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia) Body)as(Hz & Lz).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exists a1,b1;exact(balance_phrase h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct
(path_mapped _ _ _ _ Ms Next)(bal_inv_frame h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz) Tail Lf).
Qed.
End QaAK.

Module QbgB.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa QjA.

Import Q0k QaA6 QaHq Qpy QbC Qcj Qel Qea Qav QhL QcP QkH Qbh.

Import QaAK Qbl Qcq.
Definition copy_bindings (q:prog 64):prog 64:=
(panLang.DecCall (strlit "av") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "addr") One (strlit "to_address_masked") [(panLang.Var Local (strlit "av"))]
(panLang.DecCall (strlit "mstart") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "cstart") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "size") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "n") One (strlit "sat_word") [(panLang.Var Local (strlit "size"))]
(panLang.DecCall (strlit "w") One (strlit "words_of") [(panLang.Var Local (strlit "n"))]
(panLang.DecCall (strlit "x") (Comb [One; One]) (strlit "extend_memory_cost1") [(panLang.Var Local (strlit "mstart")); (panLang.Var Local (strlit "size"))]
(panLang.DecCall (strlit "acc") One (strlit "access_gas_cost") [(panLang.Var Local (strlit "addr"))]
(panLang.DecCall (strlit "cost") One (strlit "add_sat") [(Op asm.Add [(panLang.Var Local (strlit "acc")); (panLang.Const (n2w 100)); (Panop panLang.Mul [(panLang.Const (n2w 3)); (panLang.Var Local (strlit "w"))])]); (RField 0 (panLang.Var Local (strlit "x")))] q)))))))))).

Import Q4O.
Lemma meter_cells_chain {F}(x y z:state 64 F)ev:
meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.

Import QVW.

Lemma copy_heap_chain {F}(s t u:state 64 F):
operand_heap s t ->operand_heap t u ->operand_heap s u.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.

Theorem copy_binding_reads {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
mapped h ->placed_frame_buffer h ev ->bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [(Fin & (K & H) & Bt)|(u & last & c & A & M & Buf & I & K & D & C & E & Eq)].
- left;split;[exact(bal_inv_frame h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(placed_frame_buffer(state_frame y)ev);rewrite Frame;exact Bt].
split;[|exact(operand_heap_frame h x y Frame H)].
intros i Off;unfold gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:operand_heap h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & H) & Bt)|(u1 & l1 & v1 & S1 & M1 & B1 & (K1 & H1) & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj(conj(meter_cells_chain h h _ ev G0 K)(copy_heap_chain h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(meter_cells_chain h h u1 ev G0 K1)as G1.
pose proof(copy_heap_chain h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & H2) & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(meter_cells_chain h u1 u2 ev G1 K2)as G2.
pose proof(copy_heap_chain h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(bal_pop_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & H) & Bt)|(u3 & l3 & v3 & S3 & M3 & B3 & (K3 & H3) & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj(conj(meter_cells_chain h u2 _ ev G2 K)(copy_heap_chain h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(meter_cells_chain h u2 u3 ev G2 K3)as G3.
pose proof(copy_heap_chain h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(bal_pop_step_reads _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done & (K & H) & Bt)|(u4 & l4 & v4 & S4 & M4 & B4 & (K4 & H4) & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj(conj(meter_cells_chain h u3 _ ev G3 K)(copy_heap_chain h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(meter_cells_chain h u3 u4 ev G3 K4)as G4.
pose proof(copy_heap_chain h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(bal_pop_step_reads _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done & (K & H) & Bt)|(u5 & l5 & v5 & S5 & M5 & B5 & (K5 & H5) & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj(conj(meter_cells_chain h u4 _ ev G4 K)(copy_heap_chain h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(meter_cells_chain h u4 u5 ev G4 K5)as G5.
pose proof(copy_heap_chain h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "sat_word") _ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done & (K & H) & Bt)|(u6 & l6 & v6 & S6 & M6 & B6 & (K6 & H6) & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj(conj(meter_cells_chain h u5 _ ev G5 K)(copy_heap_chain h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(meter_cells_chain h u5 u6 ev G5 K6)as G6.
pose proof(copy_heap_chain h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "words_of") _ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done & (K & H) & Bt)|(u7 & l7 & v7 & S7 & M7 & B7 & (K7 & H7) & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj(conj(meter_cells_chain h u6 _ ev G6 K)(copy_heap_chain h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(meter_cells_chain h u6 u7 ev G6 K7)as G7.
pose proof(copy_heap_chain h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done & (K & H) & Bt)|(u8 & l8 & v8 & S8 & M8 & B8 & (K8 & H8) & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj(conj(meter_cells_chain h u7 _ ev G7 K)(copy_heap_chain h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(meter_cells_chain h u7 u8 ev G7 K8)as G8.
pose proof(copy_heap_chain h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(bal_access_step_reads _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done & (K & H) & Bt)|(u9 & l9 & v9 & S9 & M9 & B9 & (K9 & H9) & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj(conj(meter_cells_chain h u8 _ ev G8 K)(copy_heap_chain h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(meter_cells_chain h u8 u9 ev G8 K9)as G9.
pose proof(copy_heap_chain h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "add_sat") _ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done & (K & H) & Bt)|(u10 & l10 & v10 & S10 & M10 & B10 & (K10 & H10) & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj(conj(meter_cells_chain h u9 _ ev G9 K)(copy_heap_chain h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(meter_cells_chain h u9 u10 ev G9 K10)as G10.
pose proof(copy_heap_chain h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbgB.

Module Qdi1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Import Qazq.
Import backend_common.
Import QaLV Qdf Qat Qba.
Import Qn1 Qko.
Import QnP Q8A.
Local Opaque guest_table evaluate.
Import Qol Qa5o QaXs Qag QY QaK Qaq Qc7 Qbz QaC QhI.
Import Qa1x Qmb Qlk Qe5 QU2.
Local Opaque endpoint_pricing.
Import Qpe Qbkr Qbl.
Import Qph Qo1 QoZ Qgf Qon QhH Qaj Qol Qdk Qjq Qc7 Qbz QhI Qig QZ.
Local Opaque guest_table evaluate.
Import Qbbm QRg QbD QhV.
Import Qa9j Qcq QgD.
Import Q4t QIF Qaa5 Qay.
Import Qa4 Qaju Qaix Qkp Qclg.
 
Theorem returned_charge_alignment {F}(s t:state 64 F) rv ev(base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
len_aligned s ev ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
len_aligned t ev.
Proof.
intros M Fr Ev Bs Sa Sz (len & Len & Al) Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bound_coverage_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
 
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(X:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn;reflexivity).
assert(E:active_child een ev)by(unfold active_child;now rewrite Ge).
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
assert(L:gas_cell een ev 32=Word len)by(unfold gas_cell;rewrite Ne by auto;exact Len).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n dl)in X.
pose proof(expansion_result_length een z3 ev (w2n len)(w2n dl)v3 Me Fr E L X Cr3)as Result.
exists(n2w(w2n len+w2n dl));split.
- unfold gas_cell;rewrite Mtl,Elast;change(memory u(ev+n2w 32)%w=Word(n2w(w2n len+w2n dl)));rewrite Mt;exact Result.
- rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod (w2n len+w2n dl)18446744073709551616 ltac:(discriminate))as Mod.
pose proof(N.div_mod (w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod (w2n dl)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod ((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt ((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.

Lemma charge_alignment {F}(s t:state 64 F) ev args p ls rt r:
mapped s ->frame_record ev ->active_child s ev ->len_aligned s ev ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->len_aligned t ev.
Proof.
intros M Fr Ev Len Enter Run Flow.
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(returned_charge_alignment entry t rv ev base a b c d h i j k M Fr Ev Base Start Size Len Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
apply(len_aligned_keep s t ev Len);rewrite(f_equal fst (memory_charge_exception_unchanged entry t ex (proj1 M) Run):memory t=memory entry);reflexivity.
Qed.
End Qdi1.

Module QbMq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdZ Qel QY QT Qah QU QTi QSW Qee Qh3 Qdm Qrb QaT QZ Qaq QEi QEc Qj6 QCm QDC QQF Qa4 Qa1 QbC QQ Qa9 QbO Qea QaN QFg Qag QN QaF Qqd Qjt Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma phrase_length {F} stmt (s t:state 64 F) ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Check M Fr Gap Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:kept_class ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:bank_apart s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & L & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }
exact(stack_phrase_kept stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow).
Qed.

Lemma call_length {F}(s t:state 64 F) ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\gas_cell z ev 32=gas_cell s ev 32) ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(proj1 Lz)as(E & C & Empty & _).
destruct(Qjt.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_ & Keep).
rewrite <-Before;unfold gas_cell;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+ cbn in I;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+ rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem push_suffix_length {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(phrase_length immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Keep.
unfold gas_cell in *;rewrite(f_equal fst (eq_trans End Last):memory t=memory z),Keep,Outside;[now rewrite Mem|right].
change(w2n heap_limit)with scratchStart in Fit.
destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma push_body_length {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(phrase_length _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Good).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(phrase_length _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(eq_trans(push_suffix_length u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good) Before).
Qed.
Theorem push_dispatch_length {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
unfold gas_cell;rewrite(f_equal fst End:memory t=memory u).
exact(push_body_length en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G).
Qed.
End QbMq.

Module QQg.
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
Import QdZ Qdi1 QbMq Qel QY QT QhS Qee Qdm Qrb Qkp QaT QZ Qaq Qcq Qa4 Qqn QbC QQ Qaix Qx6 QJB QCC QXc QbO Qea QaN Qan Qbt Qag QN QaF Qqd Qug QzM Qjt QaiU Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition aligned_stack {F}(x:state 64 F) ev rec:=executing_stack_state x ev rec /\len_aligned x ev.

Lemma aligned_stack_data {F}(x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->aligned_stack x ev rec ->aligned_stack y ev rec.
Proof.
intros D (W & L);split;[exact(executing_stack_data x y ev rec D W)|].
apply(len_aligned_keep x y ev L);now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma aligned_writer {F} stmt (origin:state 64 F) ev rec:
mapped origin ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt origin (fun z=>aligned_stack z ev rec) site f args.
Proof.
intros M Fr Gap site f args Check Here s p ls rt o u At (Live & L) Enter Body Good.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:kept_class ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:bank_apart s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base & h & cap & fp & top & B' & _ & C' & _ & _ & _ & Side & _).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;right;lia. }
destruct(packet_stack_writer stmt origin ev rec _ (memory s(ev+n2w 32)%w) M Fr Gap Class
site f args Check Here s p ls rt o u At (conj Live(conj Apart eq_refl)) Enter Body Good)as(Next & _ & Keep).
exact(conj Next(len_aligned_keep s u ev L Keep)).
Qed.

Lemma mload_alignment {F}(e y:state 64 F) ev rec o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->aligned_stack e ev rec ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->aligned_stack y ev rec.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>aligned_stack_data x z ev rec E)_ _ _ Live Run Flow).
- intros root site Here;exact(aligned_writer root e ev rec M Fr Gap site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & L)Bx Ax En Ru Fl.
split;[exact(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(charge_alignment x u ev args p ls rt o' Mx Fr (proj1(proj1 W)) L En Ru Fl).
- intros x o' z Mx(W & L)E Fl.
assert(Ch:checked_effects(effect_function stack_effect 8)mload_after_charge=true)by(vm_compute;reflexivity).
split;[exact(executing_stack_phrase _ x z ev rec 8 _ Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(len_aligned_keep x z ev L (phrase_length _ x z ev rec 8 _ Ch Mx Fr Gap W E Fl)).
Qed.

Theorem nullary_aligned_run {F}(s t:state 64 F) ev rec (op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->aligned_stack y ev rec) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->aligned_stack t ev rec.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->aligned_stack z ev rec).
{ intros z r Run Good.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>aligned_stack x ev rec)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>aligned_stack_data x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Al);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Qjt.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Kept).
apply(aligned_stack_data u t ev rec(f_equal (@memory_globals _)End));split.
+ exact(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ apply(len_aligned_keep z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
* cbn in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
* rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem mload_dispatch_alignment {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->aligned_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->aligned_stack t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_aligned_run s t ev rec(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(mload_alignment (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec o M Fr Gap Buf Arena Live Body Flow).
Qed.


Lemma byte_aligned_run {F}(e y:state 64 F) ev rec cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
aligned_stack e ev rec ->evaluate(ms_body,e)=(o,y) ->launch_flow o ->aligned_stack y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(byte_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>aligned_stack_data x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(aligned_writer root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx (W & Len) Bx Ax En Ru Fl.
split;[exact(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(charge_alignment x u ev args p ls rt o' Mx Fr (proj1(proj1 W)) Len En Ru Fl).
- intros x z Gl W Bx Sx Sz (_ & Len).
exact(conj Sz(len_aligned_keep x z ev Len(frame_fields_write x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem byte_store_dispatch_alignment {F}(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
aligned_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->aligned_stack t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(nullary_aligned_run s t ev rec(n2w 83)_ _(memory_store_route false)(memory_store_code false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(byte_aligned_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 83))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Lemma wide_aligned_run {F}(e y:state 64 F) ev rec cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
aligned_stack e ev rec ->evaluate(wide_body,e)=(o,y) ->launch_flow o ->aligned_stack y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(wide_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>aligned_stack_data x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(aligned_writer root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx (W & Len) Bx Ax En Ru Fl.
split;[exact(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(charge_alignment x u ev args p ls rt o' Mx Fr (proj1(proj1 W)) Len En Ru Fl).
- intros x z Gl W Bx Sx Sz (_ & Len).
exact(conj Sz(len_aligned_keep x z ev Len(frame_fields_write x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem wide_store_dispatch_alignment {F}(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
aligned_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->aligned_stack t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(nullary_aligned_run s t ev rec(n2w 82)_ _(memory_store_route true)(memory_store_code true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(wide_aligned_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 82))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
End QQg.

Module Qa8a.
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
Import QdZ QQg QpA QP0 QFZ QHO QyP QT QU QhS QiZ Qdm Qig Qkp QaT QZ Qaq Qcq QcbG QEs Qa4 QbC QQ QbO Qea Qeg Qafx Q7U QqO QqX Qab QaN QFu Qan QJ Qbt Qag QmC Qaa QN QG QaF QgD QCa Qug QAd Qao Qjj Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma reached_output_rule {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas") ->calls_here site f args ->preserves_invocation(output_body rev)e P site f args) ->
(forall u z amount rv,reached QG.entry_call start expand_body u ->mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,out_kept x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
assert(ObsOut:forall a,observed_link ev rec a ->forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a).
{ intros a([(off & L & ->)|Hi] & _)i I;unfold outside_interval;cbn in I.
- left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,out_kept x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->Q x ->Q z).
{ intros x z K Gas(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Gas Px)|split;[split;[exact(out_kept_exec x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(out_kept_buffer x z ev Fr K Bf)|exact(out_kept_arenas x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(checked_extra_effects_sound(output_body rev)e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M output_mark _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args (or_introl eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args (or_intror eq_refl) Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs & _ & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)trap_lookup Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
* exact(trap_excludes_return _ _ _ Body).
* change(tag=strlit "EvmErr")in Fl;subst tag.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 1)(function_body guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+ apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & (Bk & Bf & Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(output_slot_address _ Mark)as(i & Off & ->).
destruct(output_slot_effect e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G & W).
apply(KQ x z);[| |exact(conj Px(conj Bk(conj Bf Ba)))].
2: { apply W;unfold outside_interval;rewrite !frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);destruct Off as[->|[->| ->]];lia. }
split;[exact G|intros a A;apply W].
assert(Ii:List.In i five_out)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.



Lemma reached_output_alignment {F}(start e y:state 64 F)(rev:bool) ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
aligned_stack e ev rec ->evaluate(output_body rev,e)=(o,y) ->launch_flow o ->aligned_stack y ev rec.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
refine(reached_output_rule start e y rev ev rec _ o (proj1 Ms) Root M Fr Gap
(fun x z E=>aligned_stack_data x z ev rec E) _ _ _ Live (proj1 Live) Buf Arena Run Flow).
- intros site f args Types Here;exact(aligned_writer _ e ev rec M Fr Gap site f args ltac:(destruct Types as[->| ->];reflexivity) Here).
- intros u z amount rv Hit Mu (W & L) Su Bu Au Arg Small Body.
split;[exact(proj1(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body))|].
exact(initialized_expansion_alignment start u z ev rv Ms Hit Fr (proj1(proj1 W)) L Body).
- intros x z K _ (W & L);split;[exact(out_kept_exec x z ev rec Fr Gap K W)|].
exact(len_aligned_keep x z ev L (out_kept_slot x z ev 32 Fr K ltac:(lia) (five_away 32 ltac:(cbn;auto 8)))).
Qed.

Lemma nullary_body_reached {F}(start s t:state 64 F) (op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock(dispatch_entry s op))).
Proof.
intros (cost & R) Fn Root Fetch M Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & _)|(exn & h & Run & _)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.

Theorem output_dispatch_alignment {F}(start s t:state 64 F)(rev:bool) ev rec:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
aligned_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
len_aligned t ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(nullary_body_reached start s t _ _ _ (output_nullary rev) (output_code rev) Root Fetch M Call)as Hit.
refine(proj2(nullary_aligned_run s t ev rec _ _ _ (output_nullary rev)(output_code rev)_ Fetch M Fr Gap Live Call)).
intros o y Body Flow;exact(reached_output_alignment start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow).
Qed.
End Qa8a.

Module QaUK.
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
Import QbP QdZ Qa8a QHO QRg QY QT Qdm QZ Qaq QaK Qcq Qa4 QbC QQ QPs QbO Q7U QqO Qab QPx QJ QN QG QbD QhV Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.


Lemma charge_nonincrease {F}(x z:state 64 F) ev args p ls rt o:
mapped x ->frame_record ev ->active_child x ev ->
QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr V (vs & _ & Found & _) Body Flow.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Found.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Found)as(amount & _ & A & ->).
set(en:=set_locals ls(dec_clock x))in *.
change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(charge_spendable en z ev amount rv M Fr V A Body);lia.
- unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst(charge_exception_unchanged en z tag ex(proj1 M)Body):memory z=memory en);lia.
Qed.

Lemma spendable_fields {F}(x z:state 64 F) ev:
gas_cell z ev 64=gas_cell x ev 64 ->gas_cell z ev 192=gas_cell x ev 192 ->spendable z ev=spendable x ev.
Proof. unfold spendable,cell_nat;intros G B;now rewrite G,B. Qed.

Theorem output_body_credit {F}(start e y:state 64 F)(rev:bool) ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
executing_stack_state e ev rec ->evaluate(output_body rev,e)=(o,y) ->launch_flow o ->spendable y ev<=spendable e ev.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(proj2(reached_output_rule start e y rev ev rec (fun x=>executing_stack_state x ev rec /\spendable x ev<=spendable e ev) o
(proj1 Ms) Root M Fr Gap _ _ _ _ (conj Live (N.le_refl _)) Live Buf Arena Run Flow)).
- intros x z D (W & B);split;[exact(executing_stack_data x z ev rec D W)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst D:memory z=memory x);exact B.
- intros site f args Types Here x p ls rt r z At (W & B) Enter Body Good.
assert(Se:stack_effect f=true)by(destruct Types as[->| ->];reflexivity).
split.
+ exact(proj1(banked_stack_invocation(output_body rev)e x ev rec site f args M Fr Gap Se Here x p ls rt r z At (conj W(fun _ _=>eq_refl))Enter Body Good)).
+ destruct Types as[->| ->].
* pose proof(proj2(neutral_stack_invocation(output_body rev)e ev rec (spendable x ev) M Fr site (strlit "stack_pop") args eq_refl Here x p ls rt r z At (conj(proj1 W)eq_refl) Enter Body Good))as Eq.
now rewrite Eq.
* exact(N.le_trans _ _ _ (charge_nonincrease x z ev args p ls rt r (path_mapped _ _ _ _ M At) Fr (proj1(proj1 W)) Enter Body Good) B).
- intros u z amount rv Hit Mu (W & B) Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|].
assert(Kept:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell u ev i).
{ intros i I;unfold gas_cell;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(spendable_fields u z ev (Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
- intros x z K Gas (W & B);split;[exact(out_kept_exec x z ev rec Fr Gap K W)|].
assert(Bank:gas_cell z ev 192=gas_cell x ev 192).
{ apply(out_kept_slot x z ev 192 Fr K ltac:(lia));intros i I;cbn in I;intuition lia. }
rewrite(spendable_fields x z ev Gas Bank);exact B.
Qed.
End QaUK.

Module QN3.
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
Import QdZ QQg QaUK QY QU Qdm Qig QZ Qaq Qcq QcbG QQ QPs QbO QqO Qab Qan QJ Qbt Qag QN QG QbD QhV Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.



Definition metered_stack {F}(origin x:state 64 F) ev rec:=
aligned_stack x ev rec /\spendable x ev<=spendable origin ev.

Lemma metered_data {F}(origin x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->metered_stack origin x ev rec ->metered_stack origin y ev rec.
Proof.
intros D (W & B);split;[exact(aligned_stack_data x y ev rec D W)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst D:memory y=memory x);exact B.
Qed.

Lemma metered_writer {F} stmt (e:state 64 F) ev rec:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,(neutral_stack_call f=true \/f=strlit "charge_gas") ->calls_here site f args ->
preserves_invocation stmt e (fun x=>metered_stack e x ev rec) site f args.
Proof.
intros M Fr Gap site f args Types Here x p ls rt r z At (W & B) Enter Body Good.
assert(Se:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
split;[exact(aligned_writer stmt e ev rec M Fr Gap site f args Se Here x p ls rt r z At W Enter Body Good)|].
destruct Types as[T| ->].
- pose proof(proj2(neutral_stack_invocation stmt e ev rec (spendable x ev) M Fr site f args T Here
x p ls rt r z At (conj(proj1(proj1 W))eq_refl) Enter Body Good))as Eq;now rewrite Eq.
- exact(N.le_trans _ _ _ (charge_nonincrease x z ev args p ls rt r (path_mapped _ _ _ _ M At) Fr (proj1(proj1(proj1 W))) Enter Body Good) B).
Qed.

Lemma metered_expansion {F}(start e:state 64 F) ev rec:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->
forall u z amount rv,reached QG.entry_call start expand_body u ->mapped u ->metered_stack e u ev rec ->
executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->
metered_stack e z ev rec.
Proof.
intros M Fr Gap u z amount rv Hit Mu ((W & L) & B) Su Bu Au Arg Small Body.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact(conj Sz(initialized_expansion_alignment start u z ev rv M Hit Fr (proj1(proj1 W)) L Body))|].
assert(Kept:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell u ev i).
{ intros i I;unfold gas_cell;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(spendable_fields u z ev (Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
Qed.
End QN3.

Module QJb.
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
Import QanC QN3 QQg QaUK Qel QY Qdm Qkp Qaq QbC QQ QPs QbO Qea QJ Qag QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Definition metered_call f:=neutral_stack_call f || bool_decide(f=strlit "charge_gas").

Theorem metered_phrase {F} stmt(s t:state 64 F) ev rec fuel r:
checked_effects(effect_function metered_call fuel)stmt=true ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->aligned_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
metered_stack s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>metered_stack s x ev rec).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(metered_data s x y ev rec Eq). }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport metered_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live (N.le_refl _)) Run Flow).
intros site f args Test Here;apply(metered_writer stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold metered_call in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.

Lemma metered_fields {F}(origin x y:state 64 F)ev rec:
metered_stack origin x ev rec ->executing_stack_state y ev rec ->
(forall i,i=32 \/i=64 \/i=192 ->gas_cell y ev i=gas_cell x ev i) ->
metered_stack origin y ev rec.
Proof.
intros ((_ & L) & B) W Keep;split;[exact(conj W(len_aligned_keep x y ev L (Keep 32 (or_introl eq_refl))))|].
rewrite(spendable_fields x y ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.

Lemma metered_chain {F}(x y z:state 64 F)ev rec:
metered_stack x y ev rec ->metered_stack y z ev rec ->metered_stack x z ev rec.
Proof. intros(_ & B)(L & C);exact(conj L(N.le_trans _ _ _ C B)). Qed.

Example selfbalance_fee_checked:checked_effects(effect_function metered_call 2)balance_fee=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:checked_effects(effect_function metered_call 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End QJb.

Module QZ7.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa Qbl QjA.

Import Q0k QaA6 QaHq Qpy QbC Qcj Qel Qea Qav QhL QcP QkH Qbh.

Import QaAK QbgB QeT Qnc Qcq Qan.
Definition copy_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition copy_warm:=warm_local(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq copy_charge(panLang.Seq copy_warm q)).
Lemma copy_warm_stops {F}(s t:state 64 F)o:mapped s ->evaluate(copy_warm,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn copy_warm=true)by(vm_compute;reflexivity).
exact(evm_free_sound(copy_warm,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

Definition writer_seen {F} main(h:state 64 F)ev f:Prop:=
exists q s args p ls rt rv z,reached main h q s /\calls_here q f args /\
QJ.entry_call s f args p ls rt /\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->gas_cell z ev i=gas_cell s ev i.

Import QN3 QJb Qkp.

Theorem copy_charge_reads input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_frame_buffer t ev /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & _) & Bt)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & _) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K). }
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ change(placed_frame_buffer(state_frame t)ev);rewrite F3.
exact(proj2(buffered_phrase copy_charge u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.

Definition copy_after_code:prog 64:=
(panLang.Seq
(panLang.If (Cmp NotEqual (panLang.Var Local (strlit "n")) (panLang.Const (n2w 0)))
(panLang.DecCall (strlit "ms") One (strlit "sat_word") [(panLang.Var Local (strlit "mstart"))]
(panLang.DecCall (strlit "cs") One (strlit "sat_word") [(panLang.Var Local (strlit "cstart"))]
(panLang.Call (Some (None, ( None))) (strlit "buffer_read") [(RField 0 (panLang.Var Local (strlit "code"))); (RField 1 (panLang.Var Local (strlit "code"))); (panLang.Var Local (strlit "cs")); (panLang.Var Local (strlit "n")); (Op asm.Add [(panLang.Load One (Op asm.Add [(panLang.Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (panLang.Var Local (strlit "ms"))])])))
panLang.Skip)
(panLang.Seq
(panLang.Call (Some (None, ( None))) (strlit "pc_add") [(panLang.Const (n2w 1))])
(panLang.Return (panLang.Const (n2w 0))))).
Definition copy_after_warm:prog 64:=
panLang.Seq (panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1 (panLang.Var Local(strlit "x"))])
(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]copy_after_code).
Lemma copy_prefix_shape:function_body guestFn_op_extcodecopy=copy_prefix copy_after_warm.
Proof. reflexivity. Qed.
End QZ7.

Module Qa8b.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa Qbl QjA.

Import Q0k QaA6 QaHq Qpy QbC Qcj Qel Qea Qav QhL QcP QkH Qbh.

Import Qcq QqO QEs Qig Qh3 QhB QeH QtC Qan Qbt.
Lemma copy_expand_reads {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\
placed_frame_buffer t ev /\guest_arenas t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(extend_reserved_invocation start x site root stack ev rec tail l bs tx msg fence first Cs Root M N
site args(conj eq_refl eq_refl)x expand_body ls rt _ t (reached_root _ _)
(conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt & Rt) & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(executing_stack_floor x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(lookup_handles_heap_words x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(linked_driver_heap_words x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qa8b.

Module Qa8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QaH QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.

Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL QkB Qke QJd Qto Qd4 Qa2.
Import Qgn Qa3.
Import QD4.
Import Qaqe.
Import Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qaw Qa3 Qb8 Qbd Qbh QaH Qam Qar QaJ Qad Qbe QaS Qae.
Import SourceSemantics Parameters.
Import Qb7 QcC Qah Qav Qap Qak Qc2 QaO Qaqv Qe6 QQ Qcc Qai Qaf Qan QJ Qcf QFH QaH QN Qha QG Qad Qfl Qiq Qe4 Qae Qfk.
Import Qam.
Import SourceSemantics.
Import QJx Qb7 Qic Qcc QcO QhX QkX Qhc.
Import QO6.
Import Qb8.
Import Qbd.
Import QaY.
Import Qfs.
Import Qai QeF QfY QfM.
Import QN QT QJ Qaf QaL Qdz Qcd Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qa1 QQ.
Import Qaa QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Import Qbk.
Import Ast HostMemory.
Import Qaon QaA QT QU Qav Qap Qak QHp QQ Qab QbQ Qg2 Qac Qag QJ Qey QfB Qaa Qbh QaH QN Qha Qmk QG Qad Qbk Qae Qao.
Import asm.
Import QaF QaN Qqs Qg1 Qaj Qa1.
Import QhI Qc7 QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau Qfn QrT.
Import Qlm QrZ Qb6 Qce Qu1 Qk3 Qbz Qa5 Qbs QeC Qcz Qeo QlS Qao.
Import Qte.
Import Qu5 QvR Qv1 Qaf Qaa Qay QdR Qfv Qak Qhe Qjl QbM Qqg QG QbS.
Import Qvn Qti.
Import QtV Qxo Qwt QvN.
Import QaW Qc6 Qqu Qkl Qct Qbg QvD Qwq Qef Qi7 Qwi Qah ProtectedGlobal.
Import QyI QgM Quo QzH Qhb.
Import QAa QfA.
Import QmO QzV Qku.
Import Qsf.
Import Qag.
Import QzW QmN Qjf.
Import QuH Qp6 QmK QaL Qbu QpV.
Import QxK Qb5 Qrd Qxs Qbt.
Import QwG QJc QJy Qd4 Qcg Qbn Qca QaK.
Import Qalg QbL QL5 Qeh Qa2.
Import QlT Qalz.
Import Qh6 QAc Qto QaiF Qoy Qadp QeQ.
Import Qpt.


Import Qa3 QY QZ QaD Qat Qar Qad QaS Qb2.
Import QJd.
Import QaA QT QU QQ Qp3 Qab QJ Qac QN QaJ Qae.
Import Qj3.
Import QaX QeE QgC QbI Qam.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qg0 Qbe.

Import QamG.
Import Qapq QbE.
Import QakQ.
Import QkB QalB Qalh.
Import QGJ Qaw.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import QJs QyR QVQ QT0 Qfa.
Import QOq QhK Qaq Qgh Qc5 QWF QXl QqM QPp QUy QWG Qqq.
Import QaH Qbh Qaz QQb Qy0 Qsl Qg2.
Import QD4 QGz.
Import Qgn QNv.
Import QL7 QLv QL8.
Import QX0 QhL QWH QX8.
Import QYk QYE QPJ.
Import Qi5 Q5I Q6P Qke.
Import Q81 QaiM Qaj3 QvA.
Import Parameters SourceSemantics.
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Import Qaj3 QalB QaiM Qalh Qb2.
Import QL8 QakQ QD4 QRD Qaaf Q81 Qao1 Qqy QapL Qap2.
Import QJd Qgn QLv Qtl QNv Qg2.
Import Qbh Qbk QIB QTk QJI.
Import extra.
Import Qag Qce QaM QaG QbP QaC QZ QfS QeY Qdj QcD QaI.
Import Qbs Qch Qjd QbB Qf3 Qai QbJ.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO.
Import Qg5 Qe9 QeQ.
Import Qj9.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import Qaj Qdn Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qw4 Qbu Qb6 QwF Qeo QbT Qay QbW.
Import Qww Qdc QdH Qbb Qap Qab QcI.
Import QdU Qanb QcW.
Import QapJ Qnv Qnl Qm0.
Import QrM.
Import Qsi QhX Qcc Qaqd Qhc.


Import QJx QFH.
Import Qaqf QapM QNF Qxu QTk QJI Qtl QIB Qbh Qbk QLv QNv.

Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QFw QaH Qgn Qy0 Qsl Qg2.
Import QD4 QhL Qali QanP.
Import Qakw QajL QacQ Qke.
Import QP5.
Import QN QT Qae Qad Qba QuF Qpk Qes Qao.
Import Qrn Qw8 Qcy QbQ QaA QaP.
Import Qah QAM QWl QUV Qej QdT.
Import Qql.
Import Qaf QG Qav QQ QarB Qbt.
Import QJ QaL QaB Qat Qac QU.
Import QamW Qaqi QHY QfB Qmk QGZ QcP.
Import option.

Import QaW ProtectedGlobal Qd2 QaR Qag QaN.
Import Qsw QarD Q7S.
Import Qae Qat QN QU.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Qdf Qgg Qkh.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 Qa1 Qip QdV Qci QjI Qag Qji.

Import Qeu Ql6 QlZ Qll.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qbc Qis Qkt QG Qak Qav.


Import Qe6 QgY Qot Qbi.
Import QbK Qaf Qbo ProtectedGlobal.
Import Qah QcC.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import Qaa QrF QGH QhO Qf2 QuY Qn8.
Import QmT Qap Qij QcG.
Import QAK Qao QbT Qju Qck.
Import QgR QdH.
Import Qfh Qdb QlB.
Import Qcd QcK QhN Qfp.
Import Qdf Qdk Qat Qhv Qfv QaM.
Import Qgz Qcu.
Import QGC QoY QhC.
Import QG0 Qgr.


Import QID.
Import QDM QcE QbA QaF QaN QfP.
Import QuP QJ QHn.

Import Qc6.
Import QTR QUx QhP.
Import Qad Q4Z Qae QgE Qi6 Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu Q2s QfT QdA.
Import Qkb Qjp Q5c QjT QaZ Q5S.
Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Q3w.
Import Q3x.
Import QWa QQj QZx.
Import Qg4.



Import QhJ QhQ QaR.
Import QiH Qco.


Import Qgc Qa6 QhF Qe5.
Import Qjn.
Import QiU Qht.

Import Qef QJa QKP.

Import QNM QN1.
Import QN7.
Import Qks.

Import Qiv.
Import QdZ QIh QPh.
Import QOp QAS Qqs QH2 QBI.

Import QmO.
Import Qaae QKQ.
Import QKX QiA Q1u QBf QiG Qmy.




Import Qbk.




Import QEc QEi QDC QFs Qnd QFg Qj6.



Import QQF QSW QTi.
Import Q3l QapZ.
Import QLT.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Import QKk.

Import Q7e.
Import QiV.
Import QadL Qaai QIN QbP Qhx Q5K Qach Q3J Qgf QjZ Qjj.
Import QP0.
Import Q7o QpR.
Import Qafy QahF Q8o QRx QrT.

Import Q9Y QAJ Q7R Qaby Qrr QXS.


Import QmG QiK Qkz QEs QhG Qig.
Import QFt.
Import Qaci.

Import Qmg QtC.
Import QahG Qh7 QagI.
Import Qnc Qyo.
Import QacR QTC Qeg.

Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 Qlt Qca.
Import QDa.
Import QIi Qwk.
Import QEV.
Import Qp7 Qeq QbA.
Import QDb QJ0.
Import QIY QFY QEW QpN.
Import QIr Qada Qaag Qx9 Qee Qff QfD.


Import QsZ Qi0 Qam.
Import Qb1 Qai.

Import Qad6 Q8G.
Import Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qafz Qi7.
Import Q2e QGd Qpr QUg Qor.
Import Qadv QoT.
Import QFz QuH Qlm Qk3.


Import Qank Q3B.
Import QBs Qdd.
Import QaF QaN.
Import QdF.
Import QVm Qfm Qp9 Qc5 QDP QNG.
Import QRh QE1.
Import QwJ.
Import QFk QLw.

Import QrD.
Import Q51 QWL QaQ Qqy.
Import QXT QMt.
Import Qaay QLD Qaz.
Import QMC QxO Qdv.
Import QzM QyT.
Import QqO QqX.
Import Qxe.
Import QLY.
Import QHk.
Import Qanj QHr QQA.
Import Q5L QWn QUK Q1m Qa7.
Import Q69.
Import Qp6 Qab2.
Import QadG.
Import QpQ Qpg QwD Qxq QAk Qad QZ1 Ql7 Qqk Qqo QLC.

Import Qx5 QeB QoS Qu2.
Import QGK QnD QP6.
Import Qjt.
Import QF6 Qua Qsp Qj0 Qiz Qax QiP QFW Qcn QcO Qex.
Import QahY.
Import QahD.

Import QsB.
Import QFP QvY Qkn Qd7.
Import QuO Qqu Qjl Qhe Qkl Qsc QaG QwQ Qir.

Import QfA QNC Qsr QkE.

Import QJw.
Import Qq3.

Import QrZ Qa1 MessageFields.

Import QcP QaO Qtr.
Import Qih QkP Qadw QIP.

Import QGD Qs6 QNm QsK Que QNb QIq QcV QaD QaP Qae.
Import QcQ.
Import QacT Q4N QafN QNx Qhf Qah1.
Import QAy QEZ Qqj QqG.
Import QmK Qiy.

Import Qul.
Import QmN QaL.
Import Qo5 Qau QeT.
Import QdS Q8g QaeG QahN.


Import QYm Qnb Qqr Q2Y Q4V QkS Qb6 Qjr.
Import QCJ Qbu.
Import Qacj QWV QWo Qcu QaA Qbs Qbg.


Import QpT.
Import QbR.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP.
Import Qdf QDW Qao.
Import QrW Qhb QbS.
Import QzA QG5.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QG8 Qmq QiR QjH Qac.

Import Qa4.
Import Qah Qno QbK Qkd.
Import Q3d QmZ QbO QaT.
Import QaaH.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import Qi2.
Import Qb5 QmE QjJ.
Import QFe.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import QNj Qcm QpW.
Import QaW QJf QUw Qwd Q8A Q0x Qwc Qag Qdl QvW.

Import QPL Q6K.
Import Qahf QTM QY1.
Import Qao5 Q17 QaaO QPS.
Import Q4y Q2T Qm6.
Import Qzn Qh3 Qro QqL.
Import QgK QagS Qcf QKU.

Import QrG QahW.
Import Qr6 Q1d Qav Qak QcW QhR Qnr.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QahZ.
Import QFX Qea Qel QaiJ.
Import QYZ.
Import QEE QmC.
Import QsE Qah0 Qug QFu.
Import Qbt.
Import QFZ Q4h.
Import Qwz Qg1 Qbo ProtectedGlobal.
Import QahE QRg Qiu QjC.
Import Qaj QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Import Qaa5 QPs QeK.
Import Qaf3 QafI QJB Q50 QHO QeR.
Import QI1 QaiK Qagh Qaix QaiX Qaju Qqd Qlo Qrb Qxl Qlp QHu Qqn QvO.
Import Qx6 QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import Qagi QpA QLi.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qn5 Qoc Qly QoN QV6 Q3H Q5e QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QY Qet Qdd Qpb Qcn QaR Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qlt QBv Qac QaA Qau Qao.
Import Qld QaT Qea Qab Qmq Qbf QiR QaB QDZ Qag QbO QdZ.
Import QD3 Qmz QDE Qoz QrH QpN Qct.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS Qadb Qig QJM QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL Q7n Qaky.
Import Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Import QT QN QJ Qaq QZ QU QgM QhG Qnd Qcq Qef QaK QQ.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.
Import QzM QlJ QcS Qaoy QaiV QMe.
Import QEs QP0 QAd Qjj QhH Qajf.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import QqO.
Import list.
Import Qamw Qnd Qapi Qapj Qapk QLY.
Import Qjt QfD QND Qdm Qbt.
Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
Import QwD QpQ Qpg QAk.
Import Qro QIr Ql7 Qih QGD.
Import Qk2 Qnj QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import QEA Qlj Qhv QtF QqU Qrv Qu3.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qfn.

Import QhC.
Import QmE.

Import QhI.
Import QgW Qay QgQ QgV QaM QfP.

Import Qc6 QQM Qk3 QJC QzT.
Import Qhe.
Import QaB.
Import QTG Qkn QMn.

Import QVl QaP.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import QRn Que.
Import ffi.
Import QvW Qr3.
Import Qta.
Import QCp QqK Qec QeW.
Import Qp4.
Import Qwc.
Import Qwd.
Import QAq QBO Qn7 QtS Qi2.
Import QBH QA2 QhV.
Import Qks.
Import Qdl QCd.
Import QEa Qvp.
Import QoN.



Import Qow Qcl Qyv QmZ.
Import QSG.
Import QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw.
Import QRn QWb QSw.
Import QWK QUe QF5 Qfq.
Import Qad3 QRe Qt6.
Import QbW Qho.
Import Qao4 QWa Qs6 Qlu.

Import Qof QFb.
Import QIv.
Import QaaM Qad4.

Import QUf.
Import Qfx Qhr.


Import QkL Qdh.
Import Qaoo QKc Que QNm.
Import Ql8.
Import Qxq QwD.

Import Qqy Qqk.


Import QnD Qqo.
Import QaaN Qff Qs2 Qrc.
Import QpR.
Import Qakx QanB.
Import QZx.
Import QHq.
Import Qq8 QgE Qm4.
Import QfS Qfo Qkw Qhl.
Import Qjp QgX Qkb QcV Qi6.

Import QjT QpD.
Import QdA.
Import QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS QkN.

Import QsT QagO Qi8.
Import Qdt QTK QIq.
Import QUr QTt Qai8 QaG.
Import Q33 QKU QsK.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Qft Qpd QH1.
Import QfT QJL Qrs.
Import QKb QJX.
Import QKF Qi4 QCq QKB.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qeb.
Import QN6 QNZ Qlz.
Import QeQ.
Import QlT QOP QNT QOE Qjz.
Import Q41 Qe9 QPo.
Import QRK QL5.
Import Q75.
Import Q8i Q7H.
Import Qg4 QdT.
Import Q4y Q2T.
Import Qeg QBI QAS Qa9.
Import Q76.
Import Qaok QaoH Qaol QLm Qame.
Import QYZ Qaox.
Import Qrb Qnw QiD QhB QRS.
Import QarM Qaqy Q1d Qnr QapI.

Import Q51 QaqR.
Import QWL Qlo Qqd Q4h QfD QND QFu.
Import QsE QcQ QEE.
Import QpK Qr6 QcJ QjX.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir.
Import QalK.
Import QI1 QIr Ql7 QGD QAk Qi0.
Import QLT Qhq QQQ Qar8.
Import QamK.
Import QMu.

Import Qox.
Import QnJ QFQ.
Import QHg.
Import QVj Qrw Qanx Qaqs QZf QeP Qdg.
Import QanN QeO.
Import QiV QF7 QMn Qor Qpr QarF Qfc.
Import QO2 QPb QiP.

Import Qmn Qvu Qcm Qcn QeV.
Import QnS QFv.
Import QHh QqG QGK QnF Qdv QwM Qd7 Qeq QgK QgN QgT QdP QK3.
Import Qlt Qjt QpW QEU.
Import QsB Qr4 QeR.
Import Qos Qua QF6 QarP QZ1 Qih Qpg Q2e QIP QpQ Qvi Qd2 Qkn QhA Qaiu.
Import QoT Qex QLC.
Import Qro Qiy Qdm QeB.
Import QoS Qp7 Qx5.
Import QNx Qhf Qul.
Import QSP.
Import QyR QGJ QaY Qfs QeF QfY QfM.
Import Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi.
Import Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax Qbb Qe7.
Import QeD Qao Qa1 QbH.
Import QcA QeA Qfb QcI QdY Qbq Qa0.
Import QbR Qab QcG QdH Qdn QcH.
Import Qbc Qcs Qdi QdO Qb9 QdB Qdc.
Import QeL Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ.
Import QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu.
Import QfC Qd6 Qe0 Qgb Qgd QaO Qf7 Qge Qcf Qgs Qgp.
Import Qgq Qfr Qej Qgt Qgj Qf0 Qgv Qgl QfR.
Import QfK QfL Qb6 QdC Qgy Qb3 Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI QgL QgB Qd1 QeI Qb4 Qgx.
Import Qc4 QcR QdN QeG Qev Qd3 QdE.
Import Qe3 QaE Qbj Qcr QcU QaX QeE QgC QbI.
Import QeS QbN Qfl Qiq Qe6 Qcv QcC.
Import Qe4 Qfk Qcc Qb7 Qic QfF Qys QoA Qhy QN0 QFh.
Import QuC Qa6 Qsq Qwa Qtb Qfy Qco QJs QVQ.
Import QT0 Qfa QOq QhK QWF QXl QqM QPp QUy.
Import QWG Qqq QPJ Qy0.
Import QNv QLv QX8 QYk QYE.
Import Qqs Qg1 QhI Qc7 QbD Qrm QuR Qko.
Import Qhj QaZ Qo5 Qrr QmY.
Import Qlm Qqg QrZ Qce Qu1 Qk3 QeC Qcz Qeo QlS.
Import Qte Qu5 QvR Qv1 QdR Qfv Qhe Qjl QbM QbS.
Import Qvn Qti QtV Qxo Qwt QvN QaW Qqu.
Import Qkl Qbg QvD Qwq Qi7 Qwi Qeh QyI.
Import Quo QzH Qhb QAa QfA QmO QzV Qsf.
Import QuH QpV QzW QmN.

Import QYD QalA.
Import QuU QamH QalX Qamt QadZ.


Import Qac7.

Import Qrd Qan Qbt.
Import QbK Q77 Q5u Qxs Q3u Qbo Qb5.
Import QxK Qaad Qbl.
Import Q9k.

Import QRm QEK.
Import Qgc Q2n Qba.
Import Q6O Qac6.
Import QW1 QJt Qacv.
Import Qaow.
Import QjU Qaom Qane.

Import QapN QSl.

Import QP5.
Import QaR QcY Qbf.
Import Qoz QbA QbF QaqT Qku.
Import QaqV.
Import Q3B Qaqz Qaf Qaa.
Import Qari Qarj Qafq QwA Qjf.
Import QarQ QarR QaqU Qp6.
Import Qasa Qasb.
Import QarS QG2 Qaic Qaoz.
Import Qasc.
Import QoK Q2f Qav QjJ.
Import QkP Qasd.
Import QaqA.

Import QasW.
Import Qaty Qmq QdF QiR.
Import Qatz.

Import QanQ QamL.
Import QU QaU Qat QgV Qbp Qdf Qdk Qcu QbO.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import QGt Qi9.
Import QzT QqQ.


Import Qc2.
Import QnW Qio QPG.
Import Qee.
Import Qa3 QY Qh6 QD4 Qgn Qac QbL Qbw Qad Qbe QaS Qb2.
Import Qajv QIB QsN QbP Qey.
Import QafW.
Import QhS Qpx QCa.

Import Qak QG QmC QOQ QeN Qasx Qbz.
Import Qa8 Qap Qai QbJ Qay.
Import QapY.
Import QrT Qalw Qaab QaeQ QaaW Qbu QT QaL QaF QaN QgH QQ Qgw QdD QrC QJV.
Import QN QmK QJ Qa5 Qbs.

Import QPL QWo QTM QY1 QPS QaaO QIN.
Import QalC QanC Qm6.
Import Qb1 Qyo Qnc QKt.
Import QCs QU7.
Import QVb Qae.
Import QOx.
Import Qmi QYC QhW QD3 QDE.
Import Qar9 QJu QIH Qasu Qmz QrH.
Import Qp9.
Import Qh3.
Import Quz Qke QJI.
Import QwG QJc QJy Qd4 QaJ Qcg Qar Qbn Qca QaK.
Import QfB QaD Qaj.
Import Qarb QOk.
Import Q2b QaqO Qams.
Import Q3V Qcq QgD.
Import QL7 QL8.
Import Qaz QZV Qast.
Import Qg0.

Import QJd Qand.
Import QpO QEg.
Import QV7 QYO QgM Qmg QSj QtG QzQ Qgh Qc5 Qbx Qcj QeT QjC Qqr Qpy Qiu QiK Qzn QGn Qct.
Import Qg2 Q5I.

Import QX7.
Import QRD Qaxg.
Import Qbd Q12 Qaw.
Import QFH Qsl Qbv2.

Import QX0 QWH.
Import QanP Qbiq QaXw QGZ QkH QcP.
Import Qdu QGz.
Import Qbk QaOa.
Import QcL QhR QcW QdU Qbr QaV QdW Qbm QaA.
Import Qbgt Q09 Q8l QMy Qvw QaT QsX Qc0.
Import Qcb.
Import Qpu Qavw QaY3 QaEo.
Import Qark QalW QpE QamI.
Import Qb8 QMC QaQ.
Import QaiI Qam.
Import QXT.
Import QhG QjB QpA Qau Qa4 QbC Qag.
Import QKT QcyC QcyD.
Import QajM QcyE QaiU QkR.
Import Qagh QqX Q7U Qafx Qbbm Qa70 Qa5s Qa9j Q4t QIF Qajf QhH Qjj.
Import QEs QP0 QAd.
Import Qhn QkB Qa2 QbU.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.
Import Qa35 QaAD.
Import QaTz Qef Qbh QeH.

Import QWp QqL Qxe QzM QqO QtC.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem rj_window_write {F}(s t o:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx & Cx & Ox)Gl D B Low High.
pose proof Cx as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Lim & BsF & TxF & Fe0 & Mg & Fi & Bs & Ts & Bl & Tx & Wa & Gr & Un & Bd).
change(w2n heap_limit)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1 & Cw2);apply Low;destruct(Bd b len Ob)as(_ & _ & E);lia. }
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n rec<=w2n r0 /\pair_packet s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj(N.le_refl _)(full_pair s ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell s p 136=panSem.Word tab ->
w2n rec<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp s ev rec tail Px)as(hp0 & Hp0).
assert(E0:hp0=hp)by(unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(xinv_high_update s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold heap_ptr_at in *;now rewrite Gl|lia].
+ intros a A;destruct(active_cell_shape_hp s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* apply Low;lia.
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & _);exact(Track b len a Ob Cw).
- split.
+ apply(chain_keep s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & _);destruct(Hdr p r0 I tab Tb)as(Ht & Hp2).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qa8c.

Module Q1G.
Import asm.
Import QaA.
Import Qae.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ.
Import Qaa QG.
Import SourceSemantics.
Import QaHq QalC QkH QpO QcQ QqL Qm6 Qa4 Qaq QgM Qmg Qef QjA Qi5 Qa6 Qap QaY Qak Qab QY QaK QGn.
Local Opaque evaluate guestAst guest_table.

Import Qpu QiE QgY Qax Qdv Qay Q3V Qbc1 QamI Qrd QpE Qbx Qac Qad.
Import extra.
Import QV7 QSj QhH QdZ QXS Qzn QtG QHO Qao Qiu QCa Qbl QjA.

Import Q0k QaA6 QaHq Qpy QbC Qcj Qel Qea Qav QhL QcP QkH Qbh.

Import QaAK QbgB QeT Qnc Qcq.
Import QZ7 Qa8b Qa1L Qig QgD.
Import QbE Qxe Qamw Qa8c Qan Qbt QtC QeH QpA.
Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Import Q4O QN3 QJb.
Lemma copy_buffer_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\meter_cells x z ev.
Proof.
intros Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_ & TopBound & _);change(w2n ev+280<=2965299200)in TopBound.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Definition copy_guard:=match copy_after_code with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match copy_after_code with panLang.Seq _ p=>p|_=>panLang.Skip end.

Lemma copy_tail_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\(metered_stack h x ev rec ->metered_stack h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\(metered_stack h x ev rec ->metered_stack h u ev rec)).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(fun A=>metered_data h s t ev rec E (G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_reads u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(fun A=>metered_fields h u y ev rec (K A) (proj1(proj1(proj1(proj2 By)))) Cells))). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I & Bz & K);exact(conj I(conj Bz K)).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I & By & K).
split.
+ exact(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r
ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+ split.
{ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
exact(proj2(buffered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr (conj(proj1(proj1(proj2(proj2 I))))By) R Lf)). }
intro A;destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
exact(metered_chain h y z ev rec (K A)(metered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr Gap (proj1(K A)) R Lf)).
Qed.
End Q1G.

Module Qa4i.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa3Z Qanf QaGq QbY Qax Qcls QaL QJ Qaf QaV Qan Qao Qac QT QN QU Qbp QMp QbWF QaM Qbc Qbq.

Local Opaque evaluate guest_table.
Definition cache_reader_body:=function_body guestFn_ws_get_storage.
Definition cache_entry_mark (p:prog 64):bool:=
match p with
| Dec tab One (panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>
bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32 /\result=strlit "m" /\f=strlit "htab_get")
|_=>false end.
Definition calls_storage_cache f:=bool_decide(f=strlit "ws_storage_trie").
Definition scoped_storage_cache_call (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>calls_storage_cache f|_=>false end.
Definition storage_cache_use:prog 64:=
match cache_reader_body with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_root_tail_read:prog 64:=
match cache_reader_body with DecCall _ _ _ _ q=>q|_=>Skip end.

Definition storage_cache_gate:prog 64:=
match storage_root_tail_read with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_cache_guard:prog 64:=
match storage_cache_gate with Seq g _=>g|_=>Skip end.
Definition cache_gate_mark (p:prog 64):bool:=
match p with Seq _ q=>scoped_storage_cache_call q|_=>false end.
Local Example storage_cache_gate_shape:storage_cache_gate=Seq storage_cache_guard storage_cache_use.
Proof. reflexivity. Qed.
Local Example root_reader_shape:cache_reader_body=
DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]storage_root_tail_read.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:
forallb(declaration_origin cache_entry_mark calls_storage_cache)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true)cache_reader_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:
guest_sites scoped_storage_cache_call cache_reader_body=[storage_cache_use;storage_cache_use].
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_prefix_helper f:=existsb(fun k=>bool_decide(f=k))storage_reader_names&&
negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true /\
forallb(excluded_entry cache_gate_mark storage_read_prefix_helper)(functions guestAst)=true /\
excludes_before_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper cache_reader_body=true /\
checked_marked_prefix cache_gate_mark storage_read_prefix_helper cache_reader_body=true /\
excludes_site scoped_storage_cache_call storage_read_prefix_helper storage_cache_guard=true /\
QaM.framed(strlit "root")storage_cache_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:
guest_sites cache_gate_mark cache_reader_body=[storage_cache_gate;storage_cache_gate].
Proof. vm_compute;reflexivity. Qed.

Local Lemma use_has_no_nested_cache {F}(s t:state 64 F):
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true ->
code s=guest_table ->reached storage_cache_use s storage_cache_use t ->t=s.
Proof.
intros Closed C At.
destruct(reach_first _ _ _ _ At)as[(_ & <-)|(body & en & Step & Rest)];[reflexivity|].
exfalso.
pose proof(child_code _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site scoped_storage_cache_call storage_read_prefix_helper body=true).
{ unfold storage_cache_use,cache_reader_body in Step.
cbn[function_body guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply excluded_body;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent guest_table.
Local Example root_reader_lookup:FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma binding_path_step {F} mark target (u s:state 64 F) k sh f args tail:
mark(DecCall k sh f args tail)=false ->
caller_path mark target u (DecCall k sh f args tail)s ->
exists p ls rt rv done,
entry_call s f args p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\
shape_of rv=sh /\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first [eassumption|reflexivity]|eassumption]]].
Qed.

Local Lemma exact_cache_binding(root:word 64):
lookup_code guest_table(strlit "ws_storage_trie")[ValWord root]=
Some(cache_body,(FEMPTY |+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_root_at_storage_cache {F}(s cache:state 64 F):
code s=guest_table ->
reached cache_reader_body s cache_body cache ->
exists (entry done:state 64 F)root,
state_frame entry=state_frame s /\
evaluate(storage_root_body,entry)=(Some(panSem.Return(ValWord root)),done) /\
has_word cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D & Parents & Root).
destruct(reached_incoming cache_entry_mark (fun _=>false) calls_storage_cache D Parents cache_reader_body s cache cache_body
C Root eq_refl E eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & _) & ->)]);[discriminate|].
assert(Mark:scoped_storage_cache_call site=true)
by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(reached_selected _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=storage_cache_use)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed & Gates & Before & Prefix & Guard & Slots).
destruct(reaches_through_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper
Closed cache_reader_body s storage_cache_use caller C Before Site Mark)
as(gate & midpoint & Marked & At & GatePath).
pose proof(reached_selected _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=storage_cache_gate)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(checked_mark_is_caller_prefix _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(binding_path_step _ _ _ _ _ _ _ _ _ eq_refl Path)
as(body & root_locals & rshape & val & done & (avs & _ & L & _) & Run & Typed & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(shaped_one val Typed)as(root & ->).
pose proof(spine_slot_sound _ _ _ _ _ (strlit "root") Tail eq_refl)as Saved.
assert(Keep:has_word midpoint(strlit "root")root)
by(unfold has_word;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=guest_table)by exact(path_code _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(reach_first _ _ _ _ GatePath)as[(Eq & _)|(q & en & Step & Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(use_has_no_nested_cache _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(storage_cache_guard,midpoint)=(None,caller) |- _=>
pose proof(framed_sound (strlit "root") storage_cache_guard Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:has_word caller(strlit "root")root)by(unfold has_word;now rewrite Fin).
change(strlit "ws_storage_trie"=fn /\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site),exact_cache_binding in Lookup.
pose proof(f_equal(fun x=>
match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end) Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End Qa4i.

Module Qbc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbW QT QU QagS QdT QQ Qat Q7S QN QaU Qau Qh0.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Lemma node_scratch_return {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratch_value sp(globals t).
Proof.
intros M Ptr E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L Ptr Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.

change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") || ext_scratch_seed f || scratch_rlp f.
Lemma storage_seed_env {F} sp:@credit_env(scratch_value sp) F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(scratch_rlp_env sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(ext_scratch_seed_env sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(node_scratch_return (set_locals ls s)t sp v M S E).
Qed.

Definition storage_helpers:=List.map strlit ["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition storage_calls:=Eval vm_compute in fold_left add_arena_routine storage_helpers storage_seed.
Example storage_check:arena_check storage_calls(function_body guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_storage,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End Qbc3.

Module Qbbo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qaw Qbl QakA Qa3 QY QT QvB QU Qgf Qsj QaY2 QuM QsY QZ QkO QQ Qa6 Qab QlH Qhk Qan QJ Qag Qjm Quz QkB QkA Qbh QaH QN Qam Qar Qke QqF Qa7 Qaz Qbv QaJ Qad Qeu Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Definition read_mark_state {F}(s:state 64 F):=
exists hp bs q,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
gas_cell s bs 72=Word(table_address q) /\table_stride q=24 /\reusable_instance_ready s hp q.

Lemma read_mark_after_tx_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 24=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
read_mark_state t.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds)
Slot M T K V Run.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(row_binding_member _ _ _ _ (Build_record_table 24 52 56 32) Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(gas_cell s tx 24=Word(table_address r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:table_address r<>table_address q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & _).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite (Keys _ (or_introl eq_refl : List.In(strlit "bs")setter_layout_keys));exact Bs|].
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A & B & C).
unfold gas_cell in *;rewrite(Keep bs 80 _ A B C (proj1(apart_as_segments _ _)Apart bs 80 Own));[exact Field|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reusable_contents_frame s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(apart_as_segments _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example mark_shapes:sget(Qhk.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qhk.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma read_mark_transfer {F}(s t:state 64 F):
read_mark_state s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->read_mark_state t.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Low & Width & Wide & Rep) Mem Gl D End.
exists hp,bs,q;unfold heap_ptr_at,gas_cell in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s t hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma tx_mark_peer {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(gs_head_set,x)=(None,z) ->read_mark_state z.
Proof.
intros M R Run.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "ts") tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QsY.hset_lookup)as ->.
pose proof(QqF.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(read_mark_transfer y (set_locals(locals x)y) (read_mark_after_tx_set (set_locals ls(dec_clock x)) y bs pl rows n bo arr tx log builder msg fence first tab key value v
R' Slot M T K V Body) eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma pre_state_mark_high {F}(x z:state 64 F) v:
mapped x ->read_mark_state x ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M (hp & bs & q & H & L & Bs & Cell & Str & Ready) Run.
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "bs") bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En QsY.hset_lookup)as ->.
pose proof(QqF.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:reusable_instance_ready (set_locals ls(dec_clock x)) hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(reusable_set_high (set_locals ls(dec_clock x)) y hp q key value rv R H L M T K V Body).
Qed.

Lemma reader_mark_step {F}(x y:state 64 F) p:
code x=guest_table ->read_mark_state x ->read_only(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=guest_table /\read_mark_state y.
Proof.
intros C Ready Check Run.
pose proof(read_only_sound _ (arithmetic_reader_sound 8) p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(read_mark_transfer x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma assigned_reader_mark_step {F}(x y:state 64 F) dst args:
code x=guest_table ->read_mark_state x ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=guest_table /\read_mark_state y.
Proof.
intros C Ready Run.
destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(arithmetic_reader_sound 8 (strlit "stor_lookup") ltac:(vm_compute;reflexivity) vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(read_mark_transfer x (set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma read_mark_at_site {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach read_storage_body s p y ->calls_here p(strlit "record_pre_state_read")args ->
read_mark_state y.
Proof.
intros M R Sk Order L Here.
cbn[read_storage_body function_body guestFn_get_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b & ls & rt & v & z & En & Body & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En skc_lookup)as ->.
pose proof(rt_same s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables (set_locals ls(dec_clock s)) z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M) Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(rt_same z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Body M).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Mark & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(tx_mark_peer x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(mapped_preserved _ _ _ _ Mark Mx))as Cu.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(Qsj.reader_entry u z2 (strlit "stor_lookup") _ _ _ _ _ Cu ltac:(vm_compute;reflexivity) En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(read_mark_transfer u x2 U Me Gl D B)as U2.
change(code x2=guest_table)in C.
do 3 (apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(assigned_reader_mark_step _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(reader_mark_step _ _ prog C U2 ltac:(vm_compute;reflexivity) Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(seq_head_call _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.

Definition world_read_frame {F}(s:state 64 F)(floor:N):=
forall site x args b ls rt z v,
lreach read_storage_body s site x ->calls_here site(strlit "ws_get_storage")args ->
QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,floor<=w2n a ->memory z a=memory x a.

Theorem read_frames_from_world {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=floor ->world_read_frame s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here [->| ->] En Body.
- pose proof(read_mark_at_site s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
intros a A;exact(pre_state_mark_high (set_locals ls(dec_clock x))z v Mx
(read_mark_transfer x (set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End Qbbo.

Module Qa1M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbW Qbl Qbc3 Qbbo QakA QaLZ QT Q7l QbGG Qsj QsY QdT QkO QQ QeT Qab QeM Qhk Qan QJ Qag QeR QlY Q7S QN Qa7 QG4 Qay.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition storage_quiet f:=storage_calls f && evm_quiet_fn f.
Example storage_cursor_checks:
invariant_check neutral_statement storage_quiet(function_body guestFn_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem storage_cursor_at {F}(s t:state 64 F)root sp q:
mapped s ->scratch_value sp(globals s) ->
invariant_check neutral_statement storage_quiet root=true ->
lreach root s q t ->scratch_value sp(globals t).
Proof.
intros M Ptr Test L.
refine(reflected_lexical_invariant root s (fun x=>scratch_value sp(globals x)) _ (proj1 M)
storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 Mx) Quiet En Run Flow)as(v & ->).
destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
exact(Env f Good vs body ls rt Lookup (dec_clock x) z v Mx H Run).
Qed.

Definition world_body:=function_body guestFn_ws_get_storage.
Definition world_leaf f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/
f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition world_allow f:=evm_quiet_fn f && (arithmetic_reader 8 f ||
bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/world_leaf f)).
Example world_checked:invariant_check neutral_statement world_allow world_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_keeps_memory {F}(s t:state 64 F) args b ls rt v:
code s=guest_table ->QJ.entry_call s(strlit "heap_release")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[function_body guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(ret_const _ _ _ _ Run)).
Qed.

Definition world_leaves {F}(s:state 64 F)(floor:N):=
forall site x f args b ls rt z v,
lreach world_body s site x ->calls_here site f args ->world_leaf f ->
QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
unchanged_above x z floor.

Theorem world_high {F}(s t:state 64 F)floor sp ret:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall site x args,lreach world_body s site x ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas x) ->
world_leaves s floor ->evaluate(world_body,s)=(Some(panSem.Return ret),t) ->
unchanged_above s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_above s x floor ->unchanged_above s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit world_body s (fun x=>unchanged_above s x floor) Same world_allow _ M world_checked
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args b ls rt r (proj1 Mx) Quiet En Body Flow)as(v & ->).
rewrite <-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(Qsj.reader_entry x z f args b ls rt _ (proj1 Mx) Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
rewrite(allocating_call_memory vs b ls rt (dec_clock x) z v Lookup (proj1 Mx) Body);reflexivity.
+ now rewrite(release_keeps_memory x z args b ls rt v (proj1 Mx) En Body).
+ destruct(Arena site x args At Here)as(hp & fp & top & P & O).
pose proof(storage_cursor_at s x world_body sp site M Ptr (proj1(proj2 storage_cursor_checks))At)as K.
unfold scratch_value,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as <-.
destruct(decoder_rlp_result x z (strlit "rlp_decode_fully") args b ls rt _ hp fp top (or_introl eq_refl) Mx P O En Body Logic.I)
as(_ & _ & _ & Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+ exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.

Theorem world_read_at {F}(s:state 64 F) sp floor:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall x z v,reached read_storage_body s world_body x ->scratch_value sp(globals x) ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
world_leaves x floor) ->
world_read_frame s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
pose proof(storage_cursor_at s x read_storage_body sp site M Ptr (proj1 storage_cursor_checks)L)as K.
destruct(Sites (set_locals ls(dec_clock x)) z v
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qhk.call_child _ _ _ _ _ _ _ Here En)) K Body)as(A & W).
exact(world_high (set_locals ls(dec_clock x)) z floor sp v Mx K Bound A W Body).
Qed.
End Qa1M.

Module Qdi2.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbyM QbGh QT QU QaJP Qa8X QaFg QbGj QZ QQ Qat QaB QbQ QN QaU QG4 Qau Qay QaDA QZ3 Qh0 Qbpm Qe2 QZR QayJ QbK2 QaFh QaCQ QbK3 Q3s Qajj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

 
Inductive below_stack (hi:N)(m:word64->word_lab 64):word64->Prop:=
| below_nil:below_stack hi m(n2w 0)
| below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->
below_stack hi m prev ->below_stack hi m q.

Lemma below_head hi m q:q<>n2w 0 ->below_stack hi m q ->
w2n q+88<=hi /\exists prev,m q=Word prev /\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.

Lemma below_transfer fs m m' lo top hi:
witness_chain m lo scratchEnd top fs ->below_stack hi m top ->
(forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ & Low & _ & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ B)as(End & p & L & Rest).
rewrite Link in L;injection L as <-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.

Definition ceiling_state {F}(s:state 64 F)hi:=
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\
exists top,has_word s top_key top /\below_stack hi(memory s)top.

Lemma decode_cursor_le {F}(s t:state 64 F) hp fp sp root fs:
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->
exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _) E.
rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as [(Val & Pt & _)|[(child & Val & _ & Pt & _)|(f & New & _)]].
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in D.
pose proof (record_decode_tail entry u q D Tail) as Install.
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert (Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as(_ & _ & _ & _ & G & _).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.

Lemma body_ceiling {F}(s t:state 64 F)hp fp sp root fs mode hi:
witness_configuration s hp fp sp root fs mode -> ceiling_state s hi ->
evaluate(snd witness_loop,s)=(None,t) -> ceiling_state t hi /\ unchanged_above s t hi.
Proof.
intros Config ((sp0 & Ptr & Bound) & r0 & T0 & Stack) Run.
pose proof Config as (M & P & O & Top & Md & Ch & Own & Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as <-.
pose proof(same_local_word s top_key root r0 Top T0)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next & m & _ & Pt & _ & NewTop & _ & _ & Other & _).
destruct Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite frame_slot_offset by lia;lia).
assert(Outside:unchanged_above s t(w2n root+88))by
(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+ rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+ eapply below_transfer;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(w & _ & ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold has_word,top_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+ pose proof Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
destruct f as[|slot].
* destruct(extension_iteration_link s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia) Cap Ch Run)
as(q & L & T & Keep).
rewrite Link in L;injection L as <-.
destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia) Cap Ch Run)
as(_ & _ & _ & _ & Pt & _).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply below_transfer;[exact Tail|exact Rest|intros;apply Keep;lia].
* destruct(proj1 Own)as(br & Br & Fit).
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0
M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as(_ & _ & _ & _ & _ & Pt & _).
pose proof(branch_iteration_frame s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as Keep.
pose proof(branch_iteration_link s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(below_transfer fs _ (memory t) _ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot <? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q & Eq & T);rewrite Link in Eq;injection Eq as <-;exists prev;auto.
- destruct(decode_cursor_le s t hp fp sp root fs Config Run)as(next & PtrNext & LE).
destruct(decode_iteration_slice s t hp fp sp root fs M P O Top Md Ch Own Run)as(High & Cases).
pose proof(below_transfer fs _ (memory t) _ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_ & T)|(q & T & _ & Link & Room & _)].
+ exists root;auto.
+ exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.

Theorem prefix_ceiling {F}(entry last:state 64 F)rank hi:
witness_ranked entry rank -> ceiling_state entry hi ->
witness_prefix entry last -> unchanged_above entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,witness_ranked last n) /\ ceiling_state last hi /\ unchanged_above entry last hi).
{ induction Trace as [|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as ([n [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & Safe & Mem).
+ change(eval s (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ destruct(witness_body_progress (dec_clock s) t h fp sp root fs mode C Run) as (k & _ & Next).
destruct(body_ceiling (dec_clock s) t h fp sp root fs mode hi C Safe Run)as(End & Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.


Theorem witness_decoder_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->
return_cell s (function_body guestFn__decode_witness_node_body) a (memory s a).
Proof.
intros M P O Fit;apply declarations_cell.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cell.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Safe:ceiling_state entry (w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(prefix_ceiling entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.

Lemma mpt_wrapper_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_high entry hp fp sp a M P O Fit _ _ Run) end.
Qed.

Lemma witness_node_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_high entry hp fp sp a M Ptr Ord Fit _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qdi2.

Module Qdi3.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qdi2 QT QU QaJP QbPH QbGj QZ QaC Qfo QaM QQ Qat QaB QaZ Qbeo QbQ QpG QN QaU Qau Qay QaDA QZ3 Qh0 Qbpm Qe2 Qcu Qae Qbj4 QaxB QaDD Qcjr QaFh Qnk QaCQ QgQ QbK3 Q3s Qajj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition heap_root {F} (s:state 64 F) := has_word s go_key (n2w 0) /\
has_word s empty_mode(n2w 0) /\ exists c,has_word s(strlit "result")c /\ w2n c+32<=scratchStart.
Lemma exit_heap_root {F} (s t:state 64 F) hp fp sp root fs mode:
witness_configuration s hp fp sp root fs mode ->has_word s go_key(n2w 1) ->
evaluate(snd witness_loop,s)=(None,t) -> has_word t go_key(n2w 1) \/ heap_root t.
Proof.
intros C Go Run;pose proof C as (_ & _ & Ord & Top & Md & Ch & _ & Cases).
destruct Cases as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(enter_resolution s Md) in Run;unfold has_word;rewrite(framed_sound go_key resolve_arm eq_refl s t None Run I);exact Go.
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & [= <-] & ->);right.
unfold heap_root,has_word,empty_mode,go_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_ & Bound & _);lia]]].
+ left;rewrite(enter_resume s root Md Top (proj1 Ch)) in Run;unfold has_word;rewrite(framed_sound go_key resume_nonempty eq_refl s t None Run I);exact Go.
- left;rewrite(enter_decode s Md) in Run;unfold has_word;rewrite(framed_sound go_key decode_arm eq_refl s t None Run I);exact Go.
Qed.
Theorem scan_root_high {F} rank (s t:state 64 F) hp a:
witness_ranked s rank ->heap_mark s hp ->has_word s go_key(n2w 1) ->
scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->
exists child next,has_word t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as [rank IH] using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(same_local_word s _ _ _ Go Stop) as Eq;discriminate.
- assert(H:heap_mark s h) by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
change(eval s(fst witness_loop)) with(eval s(Cmp NotEqual (Var Local go_key)(panLang.Const(n2w 0)))) in E.
cbn [eval] in E;rewrite Go in E;cbn [word_cmp ValWord] in E.
destruct(clock s=?0) eqn:NoClock;[discriminate E|].
destruct(evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof(witness_ordinary _ _ _ B) as Ok;destruct res;try contradiction;discriminate E.
+ destruct(body_heap_frame (dec_clock s) u hp fp sp root fs mode C B) as ([next [U Rise]] & _).
destruct(exit_heap_root (dec_clock s) u hp fp sp root fs mode C Go B) as [On|(Off & Md & child & Res & Room)].
* destruct(witness_body_progress (dec_clock s) u hp fp sp root fs mode C B) as (k & Lt & R).
destruct(IH k Lt u t next R U On Fit E) as (child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t)) in E;rewrite(stopped_witness u Off) in E;injection E as <-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by (assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem decoder_return_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->
return_cache s (function_body guestFn__decode_witness_node_body) hp a.
Proof.
intros M P O Fit;apply declarations_cache.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cache.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Go:has_word entry go_key(n2w 1)) by(unfold entry,go_key,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(scan_root_high _ entry u hp a Rank (proj1 P) Go Fit L) as (child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Res in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
Lemma mpt_wrapper_bound {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->return_cache s (function_body guestFn__decode_witness_node_mpt) hp a.
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(decoder_return_high entry hp fp sp a M P O Fit _ _ Run) as (child & next & Val & Other & Ptr & Rise) end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) as (-> & ->) end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma witness_node_bound {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratchStart<=w2n a ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(mpt_wrapper_bound entry hp fp sp a M Ptr Ord Fit _ _ Run) as (child & next & Val & Other & Hp & Rise) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Finish) as (-> & ->) end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma install_hash_high {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (right;destruct Ot as(_ & Bound & _);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma cache_return_high {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_hash_high s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_ & _ & B & C & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:QpG.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj2(proj2 Post))) a Fit).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_high node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit) as Keep.
destruct(witness_node_bound node_entry parsed hp fp sp nd a M1 P1 O1 R2 HighAddr) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_high start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End Qdi3.

Module Qcl7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3E QaLb Qdo Quz QbV Qdi3 Qar Qbl Qag Qsj QQ Qay QyU Q9l QjZ QaA Qgf QG4 QN QZ QT Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem storage_trie_high {F}(e t:state 64 F) hp fp sp ws item v:
mapped e ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
sourceBase<=w2n ws ->witness_storage_cache e hp ws item ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
unchanged_above e t (w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite (f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_ & _ & _ & _ & Ready).
assert(Bound:w2n heap_limit<=w2n a)by
(change(scratchStart<=w2n a);destruct O as(_ & _ & Fp & Sp & _);lia).
pose proof(reusable_set_high e3 z3 stop item ok ov v3
(fresh_instance_is_reusable e3 stop item Ready) Pstop (proj2 Span)
Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(public_decoder_high e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal (fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End Qcl7.

Module Qa9H.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaB QbP Qae QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qajk Qbp QaU Qaq Qgg Qdk Qau Qls QdG Qa9.
Import Parameters.

Import QcMk Qcu4.
Definition outside_header (frame:heap_assertion)(base:word 64)(size:N):=
forall a,cells frame a ->w2n a < w2n base \/ w2n base+size<=w2n a.

Definition separated_header_tail {F} (header:mlstring) size names p:=
forall (s t:state 64 F) base hp ret frame,
code s=guest_table ->has_word s header base ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).

Lemma separated_tail_decl {F} header size names key e p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(returned_scalar_declaration _ _ _ _ _ _ Run) as(w & u & Tail & Mem);rewrite Mem.
apply(Next (set_var key(ValWord w)s) u base hp ret frame C
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars) Hp Floor Limit Tail Below Saved).
Qed.
Lemma separated_tail_alloc {F} header size names key args p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run) as (fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc) in *;set(entry:=set_var key(ValWord hp)v) in *.
change(holds frame(memory u)).
apply(Next entry u base (heap_next hp bytes) ret frame Ca
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma separated_tail_store {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names (Seq (Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(scalar_value _ _ _ Scalar Names) as (v & V).
assert(A:eval s (Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w)) by exact(increment_eval s header base off Ptr).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (Store(Op Add[Var Local header;Const off])e) eq_refl) Run)
as (u & Store & Tail).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord flatten mem_stores] in Store;unfold mem_store in Store.
destruct(classical_dec _) in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE (base+off)%w v (memory s))s) in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _ ) as [Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt heap_limit);lia].
Qed.
Lemma separated_tail_return {F} header size names e:@separated_header_tail F header size names (panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma separated_tail_clamp {F} header size names key g (constant:word 64) p:
key<>header ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as [[[w]| | ]|];try discriminate Run.
destruct(negb _) in Run.
- rewrite(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct(is_valid_value _ _ _ _) in Run;[|discriminate].
assert(Scalars:scalar_bindings names(set_var key(ValWord constant)s)).
{ intros k In;apply(scalar_local_put names key s constant Names k);right;exact In. }
exact(Next (set_var key(ValWord constant)s)t base hp ret frame C
(header_local_put _ _ _ _ _ Diff Ptr) Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip) in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.

Lemma separated_header_constructor {F} header names bytes tail (s t:state 64 F) hp ret frame:
@separated_header_tail F header (w2n bytes) names tail ->
code s=guest_table ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run)
as (base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size]) in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid) in *;set(entry:=set_var header(ValWord hp)v) in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp (heap_next hp bytes) ret frame Code);try assumption.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(scalar_local_put names header v hp Names k);right;exact In.
- unfold entry,v;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma separated_table_fields {F}:
@separated_header_tail F (strlit "t") (w2n table_header_bytes)[strlit "key_len";strlit "cap"] fresh_table_fields.
Proof.
cbv [fresh_table_fields function_body guestFn_htab_new body].
repeat first[solve[apply separated_tail_return]|
apply separated_tail_clamp;[discriminate|]|
apply separated_tail_decl;[discriminate|]|
apply separated_tail_alloc;[discriminate|]|
apply separated_tail_store;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem fresh_table_frames_outside {F} (s t:state 64 F) hp key_len cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "key_len")key_len ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n table_header_bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(separated_header_constructor (strlit "t") [strlit "key_len";strlit "cap"] table_header_bytes fresh_table_fields s t hp ret frame
separated_table_fields C);try assumption.
intros k [<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qa9H.

Module Qajg.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qeb Qb9 Qm2 Qe8 Qei Qi8 Qau Qhx.
Import list.
Import extra.
Local Opaque evaluate guest_table.
Definition first_written_insert(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "written");e;Const(n2w 1)].

Theorem first_written_effect {F}(s t:state 64 F) tab stop e:
mapped s ->has_word s(strlit "written")tab ->created_table s tab stop 20 24 ->
evaluate(first_written_insert e,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\heap_ptr_at t stop /\
owned_heap_table t stop tab 20 24 (separated_segments no_segments tab 24) /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W (Hp & Al & Size & New) Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(Qbp.shaped_one val(eq_sym Shape))as(k & ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")k /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
destruct(first_owned_table_insert en u tab stop 20 24 no_segments k (n2w 1) rv New ltac:(intros b len H;contradiction) Hp (proj2 Size) M T K V Body)
as(Ptr & Ready & _).
destruct New as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(empty_table_set_ready en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(empty_setter_outside en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body).
unfold outside_table;lia.
Qed.
End Qajg.

Module Qaif.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Theorem authorization_table_constructor {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->heap_ptr_at s hp ->sourceBase<=w2n hp ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 8) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
rv=ValWord hp /\(exists stop,created_table t hp stop 20 24) /\ scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h & os & fs & warm & Ptr & A & Hi & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(returned_record_constructor s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity) K C Run)
as(Id & top & New).
pose proof New as(End & Al & Size & _).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact Id|split;[now exists top|split;[|intros a [Before|After];[exact(Keep a Before)|]]]].
2:{ exact(fresh_table_frames_outside s t hp _ _ rv (word_points_to a (memory s a)) (proj1 M) H Hi K C Run (fun x Eq=>or_intror (eq_ind_r (fun y=>w2n hp+88<=w2n y) After Eq)) eq_refl). }
refine(registered_scan_message_field s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H End Al ltac:(lia) _ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.

Import list.
Import extra.
Definition authorization_table_args:list(exp 64):=[Const(n2w 20);Const(n2w 8)].

Local Opaque evaluate guest_table.
Lemma authorization_table_entry {F}(s:state 64 F)p ls rt:
code s=guest_table ->QJ.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
p=function_body guestFn_htab_new /\has_word (set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\
has_word (set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C (vs & Args & Look & _).
cbn[authorization_table_args extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem authorization_table_call {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan (set_locals ls(dec_clock s)) ->owns fence (w2n first-w2n fence) ->
QJ.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists hp stop,heap_ptr_at s hp /\rv=ValWord hp /\created_table t hp stop 20 24 /\scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(authorization_table_entry s p ls rt (proj1 M) Enter)as(-> & K & C).
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & _).
destruct(runtime_builder_write_counts _ bs tx msg fence first owns (proj1(proj1 Gr)))
as(h & row & d & ac & sc & H & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(reusable_table_contents_segments _ hp _ _ _ _ Rep Base Wide (table_address row)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
match type of Run with evaluate(_,?en)=_ =>
destruct(authorization_table_constructor en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv
M Gr Own Ptr ltac:(lia)
K C Run)as(Id & (stop & New) & Scan & Keep) end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End Qaif.

Module QVX.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Local Opaque evaluate guest_table.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.

Definition authorization_catalog_names {F}(s t:state 64 F):=
forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.

Theorem authorization_table_binding {F} root (start s t:state 64 F) key q raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
let binding:=DecCall key One(strlit "htab_new")authorization_table_args q in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->
evaluate(binding,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last,heap_ptr_at s hp /\has_word next key hp /\created_table next hp stop 20 24 /\scan next /\
reached root start q next /\evaluate(q,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(finished_bind_to_frame raised root start s t key One _ _ q ret (proj1 M)
(evm_safe_callee_sound 4 _ constructor_safe) At Run)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & Tail & Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:QJ.entry_call s(strlit "htab_new")authorization_table_args p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s)) in *.
assert(Same:forall (x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->
memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(registered_scan_same_data x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(authorization_table_call s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val
M (Same s en M eq_refl eq_refl eq_refl eq_refl Seed) Own Ent E)as(hp & stop & H & -> & New & Gr & Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in *.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next (mapped_preserved _ en _ _ E M) eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+ destruct(authorization_table_entry s p ls rt (proj1 M) Ent)as(-> & _).
intros k I;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(run_keeps_key k _ A (_,en)(proj1 M) B _ _ E).
+ split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QVX.

Module QxD.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qeb Qb9 Qm2 Qe8 Qei Qi8 Qau Qhx.
Import list.
Import extra.
Import Qajg QVX QbI QcU QRK QagW Qfl QbX Qkv Qbo.
Local Opaque evaluate guest_table.
Definition prefix_base:word 64:=n2w 88.
Definition auth_table_state {F}(s:state 64 F) tab:=table_state s prefix_base tab 20 24.
Lemma owned_auth_state {F}(s:state 64 F) tab stop:
heap_ptr_at s stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->sourceBase<=w2n tab ->
owned_heap_table s stop tab 20 24(separated_segments no_segments tab 24) ->auth_table_state s tab.
Proof.
intros Hp Al Hi Base (ks & ns & ord & half & pos & next & _ & Ready & Range & Count & Min & Ak & An & Ao & End).
apply(owned_to_state s stop prefix_base tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges & KeyStart & KeyEnd & _) & _) & _).
destruct Ranges as(NodeStart & NodeEnd & OrderEnd).
unfold table_outside_segment,segment_apart;change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem authorization_table_insert {F}(s t:state 64 F) tab ptr e:
mapped s ->has_word s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
auth_table_state s tab ->evaluate(first_written_insert e,s)=(None,t) ->
auth_table_state t tab /\ authorization_catalog_names s t /\ locals t=locals s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,query_words ptr 20 a ->contained_word prefix_base(w2n tab-w2n prefix_base)a).
{ intros a(j & J & ->);unfold contained_word;rewrite (query_cell_address ptr 20 j Fit J);change(w2n prefix_base)with 88;
change sourceBase with 2701131776 in Lower;pose proof(N.div_mod (w2n ptr+j) 8 ltac:(discriminate));
pose proof(N.mod_lt (w2n ptr+j) 8 ltac:(discriminate));lia. }
destruct(table_insert_step s t (strlit "written")e prefix_base tab ptr 20 24 3 M Run W Key ltac:(lia)
(access_key_width _ (or_introl eq_refl)) eq_refl ltac:(lia) (N.le_refl 88) ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Lower;lia)
Fit Cover State)as(St & Low & Grow & Loc & Dom & Byte & Code & Names).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")ptr /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold decoder_catalog_globals;cbn[List.In];tauto).
apply(set_frames_withdrawal_globals en u rv (proj1 M) Body);unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a [Below|High].
+ destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
* apply Low;unfold contained_word;change(w2n prefix_base)with 88;lia.
* assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(guest_unmapped_cell en u _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ Fn) Body).
+ destruct State as(hp & ar & H & Al & Lim & Ct & Sep).
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
* apply(empty_setter_outside en u tab (n2w 1) 20 24 (array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (array_capacity ar) (Word(n2w 1)) rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia) ltac:(change(0<2*array_half ar);lia) Lay Body);unfold outside_table;lia.
* pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(public_set_high_cell en u tab hp _ _ _ pos 20 24 _ next (Word(n2w 1)) ptr rv Ready (proj1 Range)(proj2 Range)
ltac:(lia) ltac:(change(2<=2*array_half ar);lia) H ltac:(lia) Lim M T V K (access_key_width _ (or_introl eq_refl))Body a High).
Qed.
End QxD.

Module Quf.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qhx QxD Qbw Qar Qbj Qcr QaX Qam QcU Qad Qae QZ.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition authorization_tables {F}(s:state 64 F) written second:=
exists hp a b,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (below_owns prefix_base written) [auth_row written a;auth_row second b].

Theorem authorization_tables_initial {F}(s:state 64 F)written second stop:
sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in s prefix_base written 20 24 second ->created_table s second stop 20 24 ->
authorization_tables s written second.
Proof.
intros Base Order (hp & a & H & Al & Max & First & Apart & End) New.
pose proof(created_state s prefix_base second stop 20 24 New ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia))
as(hp2 & b & H2 & _ & _ & Second & _).
unfold heap_ptr_at in H,H2;rewrite H in H2;injection H2 as <-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(instance_group s hp (below_owns prefix_base written)[x;y]).
assert(Wid:table_key_width 20)by exact(access_key_width _ (or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:instance_ready s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:instance_ready s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:apart_from(below_owns prefix_base written)x).
{ apply(proj2(apart_as_segments _ _));intros d k (-> & ->);exact Apart. }
assert(Lo:w2n prefix_base<=w2n written)by(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:apart_from(below_owns prefix_base written)y).
{ intros d k c len (-> & ->) Seg;left;pose proof(proj1(instance_span s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:apart_from(instance_segments x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(instance_span s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z [<-|[<-|[]]];auto.
- intros z v [<-|[<-|[]]][<-|[<-|[]]] Ne;try contradiction;auto using apart_instances.
Qed.

Theorem authorization_tables_frame {F}(s t:state 64 F)written second hp top:
authorization_tables s written second ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n written<=w2n second ->authorization_tables t written second.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp Top Al Sz Dom Byte Mem Order.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(group_data_frame s t hp top _ _ Gr (proj1 Sz) Dom Byte).
intros row d k cell Row Seg (Lo & Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(instance_span s hp row d k Ready Seg)as(Low & End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.

Lemma authorization_tables_floor {F}(s:state 64 F)written second hp:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written+88<=w2n hp.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exact(proj2(instance_span s hp (auth_row written a) written 88
(proj1(proj1 Gr _ (or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End Quf.

Module QarT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import lemmas.
Import QakZ QaQ Qbe Qa2 QaD QaJ QaS Qaw Qajs Qpy Qnb Qqr Qc8.

Import QRp QbR QcC QhN QaO Qcv Qan Qsb Qf2 QgR QaP Qc2 Qax Qbc QgY QlY Qa7 Qab Qaa QJ.

Definition witness_optional:=function_body guestFn_ws_get_account_optional.
Example witness_frontier_checks:
check_marks [] witness_optional=true /\ writes_other_heap witness_optional=true /\
excludes_site mem_init_mark after_memory_init witness_optional=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem witness_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(witness_optional,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from witness_optional s 0).
{ apply(all_release_values_valid witness_optional s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer witness_optional s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post witness_optional s 0 C Base Rel (witness_optional,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.
End QarT.

Module QaC7.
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
Import Qaw QDI Qas QwC Qgh Qc5 QY QT QvB QaW Qqq QcS Qsj QuM QBz QGo QsY Qvv QAu Qxc QZ Qaq Qjq Qlu QkO QzU QQ Qa6 Qg0 Qat QaB QlH Qan QbE QkA QbRk Qbh QaH QN Qam QsM Qar Qke Qa7 Qaz Qbv QzP QaJ Qd4 Qb2 Qau Qae Quj.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

 
Import QVV QkM.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x /\runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) /\child_message_links x ev msg.
Hypotheses(M:mapped h)(Rh:runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:frame_record ev)(Links:child_message_links h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)))(Order:storage_key_order bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):child_message_links x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->child_message_links y ev msg.
Proof.
intros(L1 & L2) K;unfold child_message_links,load_table in *.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
 
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a /\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite limit_val in Hy.
intros[->|[->|[->| ->]]];rewrite frame_slot_offset by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb).
Proof. intros Rx;exact(key_apart_rfq x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(key_apart_from_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(key_apart_actual x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
 
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=guest_table ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,tstore_side ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx & Rx & Gx & Lx) C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(tstore_side ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc] N1 N2 Q;subst a.
- destruct S as(S & _);pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_ & B);rewrite frame_slot_offset in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition cold(x:state 64 F):=exists fl a b,child_access_rows x fl ev a b /\w2n fl<=w2n heap_limit /\
apart_from(fun c l=>c=kb /\l=32)a /\apart_from(fun c l=>c=kb /\l=32)b.
Lemma ev_high k:k<=184 ->w2n heap_limit<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite limit_val,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n heap_limit<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl & a & b & (Pa & Pb & Wa & Wb & Ra & Rb & Ap & Ca & Cb) & Fl & Ka & Kb2) D B Keep Lw Ww.
assert(L168:load_table(memory t)ev 168=load_table(memory x)ev 168)by(unfold load_table;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:load_table(memory t)ev 176=load_table(memory x)ev 176)by(unfold load_table;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,truncate_row x fl r ->apart_from(fun c l=>c=kb /\l=32)r ->truncate_row t fl r).
{ intros r Row Sep;pose proof Row as((Base & Width & Wide & Contents) & _).
apply(truncate_row_segments x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(reusable_table_contents_segments x fl _ _ _ _ Contents Base Wide base len Seg)as(_ & _ & End).
unfold contained_word,segment_apart in *;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
 
Local Definition saved (x:state 64 F) ws item:=
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads (x:state 64 F) ws item:=
cached_layout ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards (x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.

Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z /\forwards x z.
Proof.
intros(Mx & Rx & Gx & Lx)(fl & a & b & Car & _ & _ & _) E.
pose proof(proj1 Mx)as C.
pose proof Car as(_ & Pb0 & _ & Wb0 & _).
destruct(ordinary_call_exit _ _ x z None E Logic.I)as(vs & p & ls & rt & v & u & _ & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,wsk2_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in *.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact(proj2 Gx).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Member:List.In b ((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(rollback_sk_buffer_resident_query e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(runtime_resident_set e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(block_key_address bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len, message_table_regions bs pl rows n bo arr tx log builder fence first c len ->
forall w,contained_word c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(separated_row_set_word e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo & Size & End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(apart_as_segments _ b)(proj2(proj1 Gr b Member)) _ _ Own). }
pose proof(arbitrary_key_set_high e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(setter_layout_globals e u2 hp v2 Me Hp Al Lim Run2)as(Keys & _).
pose proof(full_globals_sound sk_key _(preserves_key_sound sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
assert(C2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq & oq & fq & wq & Hq & _ & LimH & _ & _ & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo).
unfold leave_local;cbn[set_locals].
match goal with |- sinv ?zz /\_=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in * end.
split.
2:{ intros ws item Input.
pose proof(cache_prefix_frame x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order
G1 D1 B1 (fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache & Away & _ & ht & os & fs & ws' & Lay & Apart).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _).
destruct(rollback_warm_members e ht fl ev msg os fs ws' a b _ Rows Group
(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Ews & _).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(warm_set_cache e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2
Lay Cache (fun r I=>Apart r(in_or_app _ _ _ (or_introl I))) Bin
(Apart b(in_or_app _ _ _ (or_intror Bin))) Me T K V Run2 Ru2)as Post.
exact(cached_key_frame u2 zv ws item bs pl rows n bo arr tx log builder msg fence first
Post Away Order (eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal (fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(rt_same u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+ rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+ rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(block_key_address bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+ apply High;exact(ev_high 168 ltac:(lia)).
+ apply High;exact(ev_high 176 ltac:(lia)).
+ apply(Keep fence(w2n first-w2n fence) ltac:(right;split;reflexivity));unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(Keep fence(w2n first-w2n fence) ltac:(right;split;reflexivity));unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
 
Theorem sload_calls_with_cold(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0 & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[function_body guestFn_op_sload body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[snc E0 Hc Hg|].
destruct(pop_call h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(u256_call x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_ & Sa) Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia.
- intros a Wa;right;exact Wa. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & _ & _ & L)];[snc E0 Hc Hg|].
assert(C4:code x4=guest_table)by exact(proj1(proj1 S4)).
pose proof(QkO.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 iwsk_lookup)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(block_key_address bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(block_key_address bs)));destruct S4 as(_ & _ & Ga & _);exact(proj2 Ga). }
destruct(iwsk_frame(set_locals ls5(dec_clock x4))z5 v5(block_key_address bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5 & D5 & B5 & C5 & M5 & R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(cache_prefix_frame h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first
Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(cache_prefix_frame x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first
P2 K88 KB Order G3 D3 B3 (fun a _ Outside _=>M3 a Outside))as P4.
exact(cache_prefix_frame x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first
P4 K88 KB Order G5 D5 B5 (fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma & Ra & Ga & La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(rt_same z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(block_key_address bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T & _);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma & Ra & Ga & La);destruct Q4 as(fl & a & b & Car & Fl & Ka & Kb2).
destruct(key_buffer_child_rows(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(child_access_rows_frame x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5 & _).
exists fl,a,b;split;[exact(child_access_rows_frame z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[snc E0 Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg.
- apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(charge_call x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E7)as(G7 & D7 & B7 & C7 & _ & M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf & ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+ intros a Na;apply M7;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6 /\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(charge_call x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E)as(G6 & D6 & B6 & C6 & _ & M6).
split.
2:{ intros ws item Start.
apply(cache_prefix_reads x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(cache_prefix_frame x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start) K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+ intros a Na;apply M6;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m & Em & Ew).
destruct(charge_call x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))Em)as(Gm & Dm & Bm & Cm & _ & Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+ intros a Na;apply Mm;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S & Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(cache_prefix_frame x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start) K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply lreach_deccall_inv in L;destruct L as[[E0 ->]|(b8 & ls8 & rt8 & v8 & z8 & _ & _ & _ & _ & L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem sload_calls_cached(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(sload_calls_with_cold y q g args L H G)as(S & C & _);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(sload_calls_cached y q g args L H G)). Qed.
End Sload.
End QaC7.

Module QaDP.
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
Import QN Qaq Qc5 Qp9 Qcq Qct.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaH QasU Qgh QY QwC QkC QbE QbL Qad Qaw Qar Q21.

Import QT QsY Qvv Qsj Qef Qaz Qa6 Qbv Qam Qae Qbd QQ Qa7 Qan.
Import ListNotations.

Import QaC7.

Lemma linked_cold {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
QaC7.cold ev kb s.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _)
& (bound & R) & L) Lo Hi.
destruct(rollback_warm_members s hp bound ev msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
assert(Clear:forall r,List.In r [a;b] ->apart_from(fun c l=>c=kb /\l=32)r).
{ intros r In base len c width [-> ->] Seg.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r (in_or_app _ _ _ (or_intror In))) _ _ _ _ Own Seg)as Apart.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa & Pb & Wa & Wb & _ & _ & Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a (or_introl eq_refl))|exact(Clear b (or_intror(or_introl eq_refl)))]].
Qed.

Theorem sload_site {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->
sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))
Kb Lo Hi Sk Order Ready y q g args).
Qed.
End QaDP.

Module Qan3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qa79 QnR Qa7 Qan QeM QeT Qa4 Qaz Qbv Qa6 Qhk QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import QbRr QsY Qau Q7b QaB.
Import ListNotations.


Import list.
Import QKU Qh3 Qdm QgK QaW QZ Qaq QN3 QJb QQg Qlr Qvv QkR QjB QU Qa9 QY.
Local Example transient_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma transient_frame_keys {F}(x z:state 64 F) args b ls rt r:
code x=guest_table ->QJ.entry_call x(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)transient_globals k In)
(set_locals ls(dec_clock x)) z r C Run).
Qed.

Lemma high_metered {F}(e x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->metered_stack e x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
metered_stack e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(executing_stack_floor x ev rec Live)as Low.
apply(metered_fields e x z ev rec Meter).
- exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold gas_cell;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma storage_key_around {F} fn(e x z:state 64 F) q args p ls rt r kb:
List.In fn key_handlers ->code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach(function_body fn) e q x ->calls_here q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->globals z=globals x /\unchanged_around_bytes x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(key_window fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=guest_table)by exact Cu.
assert(Quiet:evm_quiet_fn(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv & ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Run)as(Gl & W).
exact(conj Gl W).
Qed.
End Qan3.

Module Qa1N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qa79 QnR Qa7 Qan QeM QeT Qa4 Qaz Qbv Qa6 Qhk QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import QbRr QsY Qau Q7b QaB.
Import ListNotations.


Import QaKD QcS Qae Qlu QkO Qbl Qad QbP Qat QaA Qod Qdy Quj Qag.
Import lemmas.

Lemma transient_if {F}(e s t:state 64 F) g yes no ret:
lreach transient_body e(Seq(If g yes panLang.Skip)no)s ->
evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) ->
(lreach transient_body e yes s /\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/
(lreach transient_body e no s /\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/
(exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as <-;auto].
Qed.

Theorem transient_high {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(transient_journal_tail e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(QkO.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror (N.le_trans _ _ _ Fit High))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
rewrite(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest a High).
destruct(store_eval_frame _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_below.
change(w2n h+8*4<=w2n a);rewrite limit_val in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qa1N.

Module QaRB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qa79 QnR Qa7 Qan QeM QeT Qa4 Qaz Qbv Qa6 Qhk QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa1N Qvv Qaq QkO QqF.

Theorem tstore_site_high {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QqF.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_high _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run).
Qed.
End QaRB.

Module QaEp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qa79 QnR Qa7 Qan QeM QeT Qa4 Qaz Qbv Qa6 Qhk QJ QT QQ QaH QaJ QN QaE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qa1N Qvv Qaq QkO QqF.


Import Qan3 QaRB QN3 QJb QQg QeR QlY QaLZ Qbl QPs Qlr Qag QbC.

Import QHO QiD QhB Qh3 QdZ QZ QKU.

Lemma high_bank_meter {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec /\metered_stack h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec /\metered_stack h z ev rec.
Proof.
intros Fr Gap ((Live & Obs) & Meter) Keys Words.
pose proof(high_metered h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(executing_stack_floor x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Definition tstore_allowed f:=metered_call f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:invariant_check neutral_statement tstore_allowed(function_body guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_metered {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>bank_words h x ev rec /\metered_stack h x ev rec)
(fun x y H _ _ W=>conj(bank_words_data h x y ev rec H(proj1 W))(metered_data h x y ev rec H(proj2 W))) tstore_allowed _ M tstore_checked r t
(conj (conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
exact(conj(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(metered_writer _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(conj(bank_words_data h x z ev rec D(proj1 W))(metered_data h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(high_bank_meter h x z ev rec Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QaEp.

Module QaFS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QdZ Qbl QJb QN3 QQg Qbc3 QaDP QaQJ Qbbo QakA Qan3 QaEp QHO QaLZ QY QT Qah QaW QiD Qh3 Qsj QaY2 QsY QZ Qaq QKU QkO Qa4 Qlr Qef QQ Qa6 QPs QeT QgK QeM Qan QJ QeR QlY QN Qa7 Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma record_bank_meter {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec /\metered_stack h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec /\metered_stack h z ev rec.
Proof.
intros Fr Gap ((Live & Obs) & Meter) Keys Words.
pose proof(executing_stack_high_keys x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply(metered_fields h x z ev rec Meter End).
intros i I;unfold gas_cell;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition sload_allowed f:=metered_call f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:invariant_check neutral_statement sload_allowed(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example read_globals:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qah.entry_ok k gs_allow)(functions guestAst) &&
Qah.keeps_key k gs_allow read_storage_body))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma read_frame_keys {F}(x z:state 64 F) r:
code x=guest_table ->evaluate(read_storage_body,x)=(r,z) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qah.run_keeps_key k gs_allow A(read_storage_body,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition read_site_frames {F}(h:state 64 F)(rec:word 64) bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
bank_words h x ev rec ->
world_read_frame(set_locals ls(dec_clock x))(w2n rec).

Theorem sload_metered_sites {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec /\
(forall q x,lreach(function_body guestFn_op_sload)h q x ->bank_words h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>bank_words h x ev rec /\metered_stack h x ev rec).
assert(Move:forall x y,Qag.memory_globals y=Qag.memory_globals x ->P x ->P y).
{ intros x y H W;exact(conj(bank_words_data h x y ev rec H(proj1 W))(metered_data h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj (conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,sload_allowed f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body guestFn_op_sload) h P site f args).
2:{ assert(End:P t).
{ refine(checked_lexical_exit (function_body guestFn_op_sload) h P
(fun x y H _ _=>Move x y H) sload_allowed Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(reflected_lexical_invariant _ h P Move (proj1 M) sload_allowed Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
exact(conj(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(metered_writer _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(conj(bank_words_data h x z ev rec D(proj1 W))(metered_data h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(high_bank_meter h x z ev rec Fr Gap W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(record_bank_meter h x z ev rec Fr Gap W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.

Theorem sload_metered {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank & Meter & _).
exact(conj Bank Meter).
Qed.
End QaFS.

Module QaXG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae Qod QyL QbC Qau QeT.
Import combin.
Local Opaque guest_table guestAst evaluate.
 
Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:=
(forall a,Fp a->memory x a=m0 a) /\exists h,heap_ptr_at x h /\aligned 3 h /\w2n h0<=w2n h<=w2n heap_limit.
 
Definition mq_leaf(p:prog 64):bool:=match p with
|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr"))
|panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.








 




Lemma standalone_no_return {F}(x z:state 64 F) g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.




Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.


 
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.


Theorem mq_alloc site args:preserves_invocation root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa & _ & Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs & Args & Lk & _).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as <- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:has_word e(strlit "n")w)by(unfold e,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return e t w v(proj1 M)Hn Run)as(hp & Hp & Room & Upper & _ & Mt & Gt).
destruct Live as(K & h & H & A & B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(heap_ptr_at s hp)in Hp;pose proof(heap_fold s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(heap_next h w);split;[|split;[unfold heap_next;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold heap_ptr_at;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem mq_trap site args:preserves_invocation root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(ep_entry_body s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:ep_bodyof(strlit "trap_with")=function_body guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(trap_excludes_return _ _ _ Run).
- subst tag;exfalso;exact(trap_excludes_evm(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->calls_here site(strlit "heap_release")a ->Q x ->
QJ.entry_call x(strlit "heap_release")a p ls rt ->
forall w,has_word(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w /\w2n h0<=w2n w<=w2n heap_limit.


 




 




 


End MF.
End QaXG.

Module QcRe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae Qod QyL QbC Qau QeT.
Import QaXG Q9l QaA Qgf.
Import combin.
Local Opaque guest_table guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")])
(DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")]
(Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:ep_bodyof(strlit "ws_account_leaf")=leaf_shape /\ep_bodyof(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\
ep_bodyof(strlit "heap_release")=function_body guestFn_heap_release /\
FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)) /\
evm_quiet_fn(strlit "ws_account_leaf")=true /\
writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "keccak256")=true /\writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
 


Lemma mark_run {F}(x z:state 64 F) b ls rt v:code x=guest_table ->QJ.entry_call x(strlit "heap_mark")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some v /\memory_globals z=memory_globals x.
Proof.
intros C En Run;destruct leaf_facts as(_ & Bm & _).
pose proof(ep_entry_body x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->calls_here site f args ->preserves_invocation root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(mq_alloc Fp m0 h0 root start Ms site args).
- exact(mq_trap Fp m0 h0 root start Ms site args).
Qed.
 


End Leaf.
End QcRe.

Module QbDE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae QyL QbC Qau QeT.
Import QaXG Qkv Q9l QaA Qod Qhw QtD.
Local Opaque guest_table guestAst evaluate.
 
Lemma wit_below {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->heap_ptr_at s hp ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn & prior & L & N & Cap & D & Tg & R & O & E & Cv).
pose proof R as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & Al & Lim & BsTx & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]];[unfold contained_word in C;lia..|].
unfold contained_word in C.
destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(heap_fold s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _).
destruct(proj1(proj1 Gr' r I))as(Bq & Wq & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Sg)as(_ & _ & B3);lia.
- pose proof(heap_fold s hp hp' H H')as Eq;subst hp'.
pose proof(row_segments_below s hp r b len Tr Sg);lia.
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[pose proof(row_segments_below s hp outer b len TrO Sg);lia|].
pose proof(row_segments_below s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
 
Lemma stores_above ws:forall(dst:word 64) m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in *;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(ordinary_cell dst Dd)as(Lo & Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma store_above_frame {F}(x z:state 64 F) de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->
locals z=locals x /\globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(misses_words_sound y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.


 
End QbDE.

Module Qdi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae Qod QyL QbC Qau QeT.
Import QaXG QcRe.
Local Opaque guest_table guestAst evaluate.












Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 




End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 






 


End Upgrade.
End Qdi4.

Module QcRf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL.

Import QCz Qbx QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QaA QwR.
Import QFx.
Import Qto QAc QsM.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ QoG Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QHB QoW.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4.
Import QIZ Qwe Qxp QwI QI6 QkA QuM QGc.
Import QGR Q9W Q8m Qr7 QHw QEM Qar Qam Qdh Qbh QkB Qb2 Qd4 Qhw QnR QaH QiL QaE QQ Qke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu Qa72 Qbl Qel QJh Qbt Qa4 QQ QbK QiL QaE Qbk QXP Qaf ProtectedGlobal QnR.
Import Qsj QdM QKJ QB3.
Import Qr7 QHw Q8m Qaa.
Import Qbiz.
Import QbpY QbsN Q5V QoV Qna QeR Qjj QbPI QaON Qnk Qae Qod QyL QbC Qau QeT.
Import QaXG Q9l QaA Qgf.
Import combin.
Import QcRe QbDE QsU QeJ QdG Qa9 QjZ Q3n.
Local Opaque guest_table guestAst evaluate.
Definition nib_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition walk_call:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:ep_bodyof(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call /\
FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)) /\
arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
 
Lemma trie_lookup_frame {F}(s t:state 64 F) ret dst:code s=guest_table ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->
w2n dst+64<=w2n heap_limit ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_ & Dk & Rw).
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Fill & Walk).
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)
as(d & -> & Addr & Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)
as(nn & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(nibble_output_range _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
assert(Cu:code(set_locals(locals s)mid)=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold walk_call in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:QJ.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)
by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _ <-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz & Gz & _).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent ep_bodyof.


Local Opaque ep_bodyof.


 


Import Qdi4 QrU Qsw Qwp Qay Qyt Qag.






Local Transparent ep_bodyof.


Local Opaque ep_bodyof.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 




End WsDirect.
End QcRf.

Module QaTJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaFS QakA Qa1M QT Qh3 QMB QcRf QkO Qic QQ Qhk Qaf Qan QJ Q7S Qaa QN Qa7 QG QG4 Qay Qae.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.

Lemma world_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
QJ.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(initialized_system_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
destruct(sys_key_address input ctxt s0 k sys D Sys)as(base & Bg & All).
rewrite G in Bg;injection Bg as <-.
destruct(All _ _ Site)as(Bx & _);rewrite B in Bx;injection Bx as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.


Definition world_pending {F}(x:state 64 F) (floor:N):=
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Definition world_sites {F}(h:state 64 F)(rec:word 64):=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
world_pending x (w2n rec).

Theorem initialized_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qhk.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(world_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End QaTJ.

Module QaTK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiE Qa1M QaTJ QT Qax QuM QQ Qai Qdv QgY Qan QJ QaY Q7S Qaa QN Qa7 QG QG4.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.



Definition rlp_site:=is_call_to(strlit "rlp_decode_fully").
Example rlp_excluded:
forallb(excluded_entry rlp_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry rlp_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition world_writers {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.


Theorem world_sites_from_writers {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(function_body guestFn_op_sload,h))) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
(forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
world_writers x(w2n rec)) ->
world_sites h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QaTK.

Module QaSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaTK Qa1M QT QavT Qbo Qtu Qmv Qaaj Qaf Qan QJ Qaa QN Qa7 QFW QG QG4 QbK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Local Opaque guestAst.



Theorem world_hash_high input ctxt s0 k en p s args b ls rt t v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start world_body en ->
lreach world_body en p s ->calls_here p(strlit "keccak256")args ->
QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
unchanged_above s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=guest_table)by exact(path_code _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs & Av & _).
destruct(Qaaj.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src & nw & out & -> & -> & _).
assert(W:table_writes_separate (function_body guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(initialized_hash_writes input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(kc_const_len world_body en s p args 32 eq_refl ltac:(vm_compute;reflexivity) Lex Here _ nw Av eq_refl).
- refine(ptracker_site(strlit "keccak256")2 world_body en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(initialized_allocation_room input ctxt s0 k y sh xs tl u D
(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & Lo & Hi & Al).
exists hp;auto. }
exact(run_memory_cell _ (set_locals ls(dec_clock s)) addr Cs W
(function_body guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity) _ t Run).
Qed.

Definition world_state_reads {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_read_writers input ctxt s0 k x floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start world_body x ->scratchStart<=floor ->
world_state_reads x floor ->world_writers x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here [R|[T| ->]] En Run.
- exact(Reads site y f args b ls rt z v L Here (or_introl R) En Run).
- exact(Reads site y f args b ls rt z v L Here (or_intror T) En Run).
- intros a A;exact(world_hash_high input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End QaSA.

Module Qabd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QN QJ Qaf Qaa QaO QnY Qiz QPb Qd7 QnW Qd2 Qax QhN QiE Qan QiP.
Open Scope N_scope.
Import QO2 QKg Qb7 Qkn Q4r Qet Qag.
Example witness_outside_arena_writers:
forallb(excluded_entry account_witness_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site account_witness_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body account_witness_site arena_family witness_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step account_witness_site arena_family witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ witness_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.

Theorem ordinary_witness_scratch_cap {F}(start after depth st:state 64 F)frame:
code start=guest_table ->reached QG.entry_call start depth_prepare depth ->
memory_globals depth=memory_globals after ->opened_child_layout after frame ->
reached depth_prepare depth after_block_read st ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq (_ & _ & r & Cr & Gap) To.
destruct(reached_depth_record_order start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(depth_witness_order depth st _ (path_code _ _ C _ _ At)Order To)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.
End Qabd.

Module QaC8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbY Qax Qbi Qtg QrU Qot Qat Qad Qae QU Qcd QbJ Qbr QbB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qv2 Qch Qck QcK Qdz.

Import alignment.

Import extra.

Import Qan Qqm Qqf Qxj Qa1 QsU QdG QeJ QbT Qap QZ QgN QaG Qf3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qwj QapX QiT Qij Qah Qda.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).

Import QkD QB9 QyS Qarc Qaj2 QawV.
Theorem witness_hash_destination {F}(s caller:state 64 F) low:
code s=guest_table ->pointer_property(above_floor low)s ->reached query s account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\low<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(scoped_fresh_destination query s caller low account_hash Qtg.hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached query en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_lookup_hash) query en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_preserves_word {F}(en u t:state 64 F)(low:N) ret:
code en=guest_table ->pointer_property(above_floor low)en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
reached query en hash_body u ->
evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents query en u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply exact_account_hash in Mat;subst site;cbn [calls_here]in Here;destruct Here as[_ <-].
destruct(witness_hash_destination en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)account_hash_args=Some vs)in A;cbn [account_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst 20 ret
(path_code _ _ C _ _ Visit) St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia) As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QaC8.

Module Qbbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qut QEd QEo QCZ QED Qyt QEL.
Import Qo8 Qhk Qlh QjR QoB.
Import QcF Qoa Qjp QjT QcV Qi6 QgE.
Import Qlu.
Import QIS QaBn Qh9 QiW Qaqb QGC QhP QdA Qdt QaD QY QU Qeh QaH QaX QCq Qcg Qad Qcj Qod QdS QkA QlH Qp2 QEp Qa7 Qdy Qar Qvc Qpp.
Import Quj QGG QSg QNA Qatn Qat QaU QfT QlF QcU QaM Qnk.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem node_post_cap {F}(s t:state 64 F) tab keys nodes order pos size stride cap free next heap ret:
node_ready s tab keys nodes order pos size stride cap free next heap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\leaf_array_layout t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Run.
pose proof Lay as((NL & NR & OR) & KL & KR & PB & SW & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+ assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w /\gas_cell s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(allocate_unused_node s t tab next(n2w cap)ret T Hd Bn Run)as(-> & _ & Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(unused_allocation_header s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:growth_leaf_slots s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(grown_node_leaf_layout s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(pop_free_node s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _] _];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma nr_bind {F}(e:state 64 F) tab keys nodes order pos size stride cap free next heap vs bd ls rt:
node_ready e tab keys nodes order pos size stride cap free next heap ->
extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->
bd=function_body guestFn_htab_new_node /\node_ready(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T;rewrite T in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite C,nn_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(pool_links_frame e(set_locals(FEMPTY |++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma seq_store_ret {F}(s t:state 64 F) de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as -> _;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F) k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
FLOOKUP(locals s)k=Some v /\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as <- <-;split;reflexivity.
Qed.
Lemma node_eval_fwd {F}(s:state 64 F) nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(node_field_word nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma node_store_keep {F}(s u:state 64 F) nk ik dv tab nodes order cap i c(y:word 64):
evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->
FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->
array_ranges tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->
memory u y=memory s y /\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(store_locals _ _ _ _ E))].
apply(store_word_frame s u _ _ _ E);[|exact V].
exists(node_field_word nodes i(n2w c));split;[exact(node_eval_fwd s nk ik nodes i _ Hn Hi)|exact(hdr_node tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem int_post {F}(c z:state 64 F) tab keys nodes order pos size stride cap free next heap bw v:
node_ready c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->
evaluate(function_body guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->
exists idx nodes' cap',v=ValWord idx /\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\
w2n nodes'+(cap'+1)*32<=w2n heap_limit /\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C & T & _);unfold has_word in T.
cbn[function_body guestFn_htab_new_internal body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & bd & ls & rt & val & z1 & u & A & Lk & Run & Tail & ->).
destruct(nr_bind c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> & Rd').
destruct(node_post_cap _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Le & Arr).
pose proof Lay' as(Ar' & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn & u2 & Evn & Run2 & Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_ & NR & OrderFit).
destruct(seq_store_ret _ _ _ _ _ _ Run2)as(s3 & E3 & Run3).
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3 & L3).
destruct(seq_store_ret _ _ _ _ _ _ Run3)as(s4 & E4 & Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4 & L4).
destruct(seq_store_ret _ _ _ _ _ _ Run4)as(s5 & E5 & Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5 & L5).
destruct(seq_store_ret _ _ _ _ _ _ Run5)as(s6 & E6 & Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6 & L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv & Mu);rewrite Li in Rv;injection Rv as <-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold leave_local;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as _ -> _ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F) k A:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(ret_if_none s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(ends_path_sound A Ep s t E).
Qed.
Lemma fd_lookup:FLOOKUP guest_table(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fd_entry {F}(y:state 64 F) k ex m b ls rt:code y=guest_table ->
QJ.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->
b=function_body guestFn_htab_first_diff /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,fd_lookup in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];
destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma ni_lookup:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ni_entry {F}(y:state 64 F) b ls rt:code y=guest_table ->
QJ.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->
b=function_body guestFn_htab_new_internal /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,ni_lookup in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F) k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v /\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false |_=>true end.
Lemma no_store_reach {F} t(s:state 64 F) de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma node_miss {F}(s:state 64 F) jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):
FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->
w2n nodes'+(cap'+1)*32<=w2n heap_limit ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(node_addr s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt heap_limit)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite bounded_node_field with(cap:=cap')in Eq by lia;lia. }
destruct(node_dst_apart a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia) J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma s1_addr {F}(s:state 64 F) tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->
memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->
dst=node_field_word ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as <-;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma ordered_transfer {F}(s t:state 64 F) nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits live tag.
Proof. intros M D;unfold ordered_nodes,valid_field,node_link;rewrite M,D;exact id. Qed.
Lemma wp_keep {F}(s t:state 64 F) k:evaluate(insert_loop,s)=(None,t) ->walk_preserves k insert_loop=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k /\state_frame t=state_frame s.
Proof.
intros E W;destruct(walk_preserves_sound k insert_loop W s t None E)as(Obs & _);specialize(Obs I).
unfold walk_observation in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(node_miss _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem set_sites {F}(e x:state 64 F) hp r(a:word 64) de dv dst:
set_ready e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)) ->
lreach(function_body guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M & T & Hpe & _ & _ & Kw & _ & Ct);unfold has_word in T.
destruct(set_node_ready e hp r Sr)as(pos & next & live0 & slots & Rd & Pool & Bal & Nx & C2 & Sbb & Al & S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv & Lv & Sv);destruct(shape_one _ Sv)as(value & ->).
assert(Ce:code e=guest_table)by exact(proj1 M).
set(tab:=table_address r)in *;set(ar:=table_arrays_at r)in *.
unfold reusable_table_contents in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next1 & live & slots1 & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=array_capacity ar)in *.
set(size:=table_bytes r)in *.
cbn[function_body guestFn_htab_set body]in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v1 & Ev1 & _ & L)];[discriminate E0|].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(ro_call_frame e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1 & G1 & D1 & C1).
destruct(fl_entry e2 _ _ _ _ Ce En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:has_word c1(strlit "t")tab)by(unfold has_word;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdx & lsx & rtx & vx & zx & _ & _ & _ & _ & L)];[discriminate E0|].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(empty_leaf_search c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(lookup_terminal_result c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C2x:code x2=guest_table)by exact(eq_trans C1 Ce).
destruct(ro_call_frame x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4 & G4 & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold leaf_table_slot,gas_cell in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(s1_addr x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(arrays_miss tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(ret_if_none x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);
Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold leaf_table_slot,gas_cell in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & _ & _ & L)];[discriminate E0|].
assert(C4x:code x4=guest_table)by exact(eq_trans C4 C2x).
destruct(ro_call_frame x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6 & G6 & D6 & C6).
destruct(fd_entry x4 _ _ _ _ _ _ C4x En6)as(-> & Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(first_difference_result _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw & -> & Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in V7;subst v7.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as <-.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))
by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold leaf_table_slot,gas_cell in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xw & Ew & L)]];[discriminate E0| |].
{ exfalso;refine(no_store_reach _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(insert_loop,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(ordered_transfer e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:has_word xl(strlit "nodes")ns)by(unfold has_word,xl;lk;reflexivity).
assert(Ldl:has_word xl(strlit "d")dw)by(unfold has_word,xl,x6;lk;reflexivity).
assert(W0:walk_positions xl live).
{ exists root,(n2w 0);unfold has_word,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(insertion_walk_positions xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw & pw & Lnw & Lvn & Lpw & Lvp).
destruct(wp_keep xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw & Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=guest_table)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(wp_keep xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(wp_keep xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdl & lsl & rtl & vall & zl & Enl & Runl & _ & _ & L)];[discriminate E0|].
destruct(leaf_value_arg xw bdl lsl rtl Cxw Enl)as(-> & Vl & Tlx).
set(cl:=set_locals lsl(dec_clock xw))in *.
assert(Tcl:has_word cl(strlit "t")tab)by(unfold has_word;rewrite Tlx;exact Ttw).
pose proof(node_ready_transfer e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(pool_transfer e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdn & lsn & rtn & valn & zn & Enn & Runn & _ & _ & L)];[discriminate E0|].
assert(Cz:code zl=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(ni_entry xnl bdn lsn rtn Cz Enn)as(-> & Bit & Tn).
set(c3:=set_locals lsn(dec_clock xnl))in *.
assert(Tc3:has_word c3(strlit "t")tab)by(unfold has_word;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(leaf_post_ready cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)
as((nlw & -> & Nlb) & pos' & free' & next' & Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(int_post c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx & nodes' & cap' & -> & Ixb & Le & M40 & Fit' & Cs0).
change(array_capacity(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xa & Ea & L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va & Eva & ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y1 & E1 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E1)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y2 & E2 & L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E2)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y3 & E3 & L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E3)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y4 & E4 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));
(apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y5 & E5 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];
destruct(store_locals _ _ _ _ E5)as(Q & _ & _);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y6 & E6 & L)]];[discriminate E0| |nostore L].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w' & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));
nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.

 
Example set_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hs_lookup:FLOOKUP guest_table(strlit "htab_set")=Some(params(strlit "htab_set"),(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qbbp.

Module QaaP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFW QcC Qc2 QhN Qis QgY QcG Qbc Qav Qak Qax QG QQ QN QT QJ Qaf Qan Qaif Qbw QaX Qeh Qar QaH Qhx Qlu Qbbp QjZ QU Qdy Qab Qc8 QcU.
Open Scope N_scope.
Local Opaque evaluate.

Definition constructor_binding (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:
forallb(excluded_entry constructor_binding QhN.writer_family)(functions guestAst)=true /\
forallb(excluded_entry constructor_binding init_only)(functions guestAst)=true /\
excludes_site constructor_binding init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_authorization_constructor input ctxt s0 k name q s body ls rt rv fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (DecCall name One(strlit "htab_new")authorization_table_args q)s ->
QJ.entry_call s(strlit "htab_new")authorization_table_args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
exists tab stop,rv=ValWord tab /\sourceBase<=w2n tab /\created_table fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall name One(strlit "htab_new")authorization_table_args q) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(tab & Ptr & Base & High & Align).
destruct(authorization_table_entry _ _ _ _ (proj1 Ms) Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(Id & stop & New).
exists tab,stop;auto.
Qed.

Lemma authorization_table_setter {F}(s:state 64 F) name key value tab lo b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->table_state s lo tab 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")(Var Local name)
(proj1 M) Enter hs_lookup eq_refl eq_refl)as(t & _ & Arg & T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as <-.
destruct New
as(hp & a & Ptr & _ & Lim & Contents & _).
exists hp,({|table_address:=tab;table_bytes:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(fresh_contents_reusable (set_locals ls(dec_clock s))hp tab 20 24 a).
exact(table_contents_frame s _ hp hp tab 20 24 3 a Contents (N.le_refl _) (access_key_width _ (or_introl eq_refl)) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma fresh_authorization_setter {F}(s:state 64 F) name key value tab stop b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->created_table s tab stop 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(authorization_table_setter s name key value tab (n2w 0) b ls rt M Base Tab);[|exact Enter].
apply(created_state s (n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End QaaP.

Module QMa.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qbs Qbg Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Local Opaque evaluate guest_table.
Definition written_tail:prog 64:=match deleg_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition authorization_msg:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition authorization_read off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:deleg_body=
Dec(strlit "msg")One authorization_msg (Dec(strlit "te")One(authorization_read 8)
(Dec(strlit "benv")One(authorization_read 0)(DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail))).
Proof. reflexivity. Qed.
Local Opaque written_tail.

Lemma finished_word_decl {F} root (start s t:state 64 F) key e q raised ret:
reached root start (Dec key One e q)s ->evaluate(Dec key One e q,s)=(preparation_outcome raised ret,t) ->
exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\
evaluate(q,set_var key(ValWord w)s)=(preparation_outcome raised ret,u) /\state_frame t=state_frame u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(shaped_one x(eq_sym Sh))as(w & ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.

Theorem authorization_written_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last te ben,heap_ptr_at s hp /\has_word next(strlit "written")hp /\
created_table next hp stop 20 24 /\scan next /\reached root start written_tail next /\
evaluate(written_tail,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\memaddrs next=memaddrs s /\be next=be s /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At Run)as(m & u & V & At1 & R1 & F1).
rewrite Msg in V;injection V as <-.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(te & v & ReadTe & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(ben & w & ReadBen & At3 & R3 & F3).
destruct(frame_operand_cell _ _ _ _ ReadTe)as(m & Local & Te).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
destruct(frame_operand_cell _ _ _ _ ReadBen)as(m & Local & Ben).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as <-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in * end.
assert(Gc:scan caller)by(exact(registered_scan_same_data s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(authorization_table_binding root start caller w _ written_tail raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
M Gc Own At3 R3)as(hp & stop & next & last & Ptr & Written & New & G & Vis & End & F4 & Names & Loc & Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(reached_domain _ _ _ _ Vis)as Dom;pose proof(reached_domain _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold has_word;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QMa.

Module QabA.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Local Opaque evaluate guest_table.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition after_sender_insert:prog 64:=match written_tail with Seq _ q=>q|_=>Skip end.
Example written_first_site:written_tail=Seq(first_written_insert sender_read)after_sender_insert.
Proof. reflexivity. Qed.
Local Opaque after_sender_insert.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first_insert_finished {F}(s t:state 64 F) e q raised ret:
code s=guest_table ->evaluate(Seq(first_written_insert e)q,s)=(preparation_outcome raised ret,t) ->
exists u,evaluate(first_written_insert e,s)=(None,u) /\evaluate(q,u)=(preparation_outcome raised ret,t).
Proof.
intros C E;destruct raised;[|exact(returning_sequence (first_written_insert e) q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(first_written_insert e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as -> _;exfalso;exact(avoids_plain_call _ _ _ (evm_safe_callee_sound 12 _ setter_safe) s u ret C B).
Qed.

Theorem written_sender_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab stop next last te ben,heap_ptr_at s tab /\heap_ptr_at next stop /\aligned 3 stop /\w2n tab+88<=w2n stop<=w2n heap_limit /\
has_word next(strlit "written")tab /\owned_heap_table next stop tab 20 24 (separated_segments no_segments tab 24) /\scan next /\
reached root start after_sender_insert next /\evaluate(after_sender_insert,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(authorization_written_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & last & te & ben & H & Written & New & G & Vis & Tail & Frame & Names & D & B & Tv & Bv & Lm & Lt & Lb & Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(reached_code _ _ _ _ Vis)as V;pose proof(reached_code _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(first_insert_finished _ _ _ _ _ _ (proj1 Mg) Tail)as(next & Insert & End).
destruct(first_written_effect _ _ _ _ _ Mg Written New Insert)as(Gl & Loc & Ptr & Ready & Kept).
pose proof New as(Hp & Al & Size & _).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1 & _ & B1 & _).
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(registered_scan_message_field s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H Ptr Al ltac:(lia) _ (eq_trans D1 D) (eq_trans B1 B) _).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start after_sender_insert next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:authorization_catalog_names s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold has_word in *;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End QabA.

Module QafA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Definition sender_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") &&
(w2n off=?0) &&(w2n v=?1)
|_=>false end.
Definition sender_callees:=Eval vm_compute in fwd_iter 30(callees deleg_body).
Definition sender_member f:=existsb(fun g=>bool_decide(f=g))sender_callees.
Example sender_scope:
forallb(excluded_entry sender_setter sender_member)(functions guestAst)=true /\
forallb sender_member(callees deleg_body)=true /\
excludes_site sender_setter sender_member after_sender_insert=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma marked_delegation_lexical {F} mark (en s:state 64 F) site:
forallb(excluded_entry mark sender_member)(functions guestAst)=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->lreach deleg_body en site s.
Proof.
intros Closed C Visit Mark;destruct(first_called_scope _ _ _ _ Visit)as[R|(p & u & f & args & bd & ls & sh & L & Call & E & Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope)) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)Call))as Member.
pose proof(lreach_code _ _ _ _ C L)as Cu.
pose proof(excluded_reach mark sender_member Closed bd (set_locals ls(dec_clock u)) _ _ Cu
(excluded_body mark sender_member Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.

Lemma reached_written_table input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
exists gate tab stop,sourceBase<=w2n tab /\has_word gate(strlit "written")tab /\created_table gate tab stop 20 24 /\
lreach deleg_body en written_tail gate /\lreach written_tail gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
do 3 (adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(cb & cl & cr & created_value & fin & NewEntry & Run & _ & P1 & R1)];[notsite Here|].
destruct(initialized_authorization_constructor input ctxt s0 k _ _ _ _ _ _ _ _ D
(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P)) NewEntry Run)as(tab & stop & -> & Base & New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply cont_here|split;[exact New|exact(conj P1 R1)]]].
Qed.

Theorem sender_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->reached deleg_body en site s ->sender_setter site=true ->
calls_here site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed & Children & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical sender_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P1 & R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach sender_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P2)Tail(lreach_reached _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p & u & L & _)];[|inversion L].
destruct Here as[_ <-].
eapply fresh_authorization_setter;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End QafA.

Module QVw.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Import extra.
Import QxD QabA Qhx QcU.
Local Opaque evaluate guest_table.
Definition recipient_read:=authorization_read 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal (Var Local(strlit "vz"))(Const(n2w 0)).
Definition optional_recipient:=If recipient_guard (first_written_insert recipient_read) Skip.
Definition before_set_for:=match after_sender_insert with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Definition value_args:=match after_sender_insert with DecCall _ _ _ args _=>args|_=>[] end.
Example recipient_prefix_shape:after_sender_insert=
DecCall(strlit "vz") One(strlit "u256_is_zero")value_args(Seq optional_recipient before_set_for).
Proof. reflexivity. Qed.
Local Opaque before_set_for value_args.
Definition written_frame {F}(s t:state 64 F) (tab:word 64):=
authorization_catalog_names s t /\memaddrs t=memaddrs s /\be t=be s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n heap_limit<=w2n a ->memory t a=memory s a.
Lemma auth_state_frame {F}(s t:state 64 F) tab:
auth_table_state s tab ->sourceBase<=w2n tab ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->exists top,heap_ptr_at t top /\aligned 3 top /\w2n h<=w2n top<=w2n heap_limit /\
forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->auth_table_state t tab.
Proof.
intros(h & ar & H & A & Max & Ct & Sep) Base D B Move;destruct(Move h H)as(top & Ptr & Al & Size & Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(table_contents_frame s t h top tab 20 24 3 ar Ct (proj1 Size) (access_key_width _ (or_introl eq_refl)) eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(table_contents_segments s h tab 20 24 ar Ct Base ltac:(lia) b n Seg)as(_ & _ & Bound).
unfold contained_word in In;lia.
Qed.
Lemma finished_optional_recipient {F} root(start s t:state 64 F) raised ret tab ptr:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->(forall v,eval s recipient_read=Some v ->v=ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
reached root start (Seq optional_recipient before_set_for)s ->
evaluate(Seq optional_recipient before_set_for,s)=(preparation_outcome raised ret,t) ->
exists v,reached root start before_set_for v /\evaluate(before_set_for,v)=(preparation_outcome raised ret,t) /\
locals v=locals s /\auth_table_state v tab /\written_frame s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(optional_recipient,s))as[[r|]v]eqn:Opt.
{ injection E as -> _;destruct raised.
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(avoids_plain_call (strlit "htab_set") [Var Local(strlit "written");recipient_read;Const(n2w 1)] None
(evm_safe_callee_sound 12 (strlit "htab_set") ltac:(vm_compute;reflexivity)) s v ret (proj1 M) Opt).
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(frame_statement_exit (first_written_insert recipient_read) eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s recipient_read=Some(ValWord ptr)).
{ destruct(Qau.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(authorization_table_insert s v tab ptr _ M W Key Base Fit State Opt)as(Sv & G & L & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D & _ & B & _);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as <-;split;[reflexivity|split;[exact State|]].
destruct State as(h & ar & H & _);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End QVw.

Module QagX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Definition recipient_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:
forallb(excluded_entry recipient_setter sender_member)(functions guestAst)=true /\
excludes_site recipient_setter sender_member before_set_for=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem recipient_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->reached deleg_body en site s ->recipient_setter site=true ->
calls_here site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical recipient_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Mark|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & _ & P4 & R4)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach recipient_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P4)Tail(lreach_reached _ _ _ _ R4));congruence. }
unfold optional_recipient in At.
destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Mark].
destruct Here as[_ <-];eapply authorization_table_setter;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End QagX.

Module QbsS.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Import extra.
Import QxD QabA Qhx QcU.
Import Qbs Qbg QVw Qt8 Qbl.
Local Opaque evaluate guest_table.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem before_second_table {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab gate last te ben,heap_ptr_at s tab /\auth_table_state gate tab /\scan gate /\written_frame s gate tab /\
reached root start before_set_for gate /\evaluate(before_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")tab /\has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd (ptr & Lower & Upper & _ & Recipient) Root Run.
destruct(written_sender_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & outer & te & ben & H & Hp & Al & Size & W & Ready & Sg & Visit & Tail & Frame & Names & Tv & Bv & Lm & Lt & Lb & Keep).
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(C:code gate=guest_table)by(rewrite(reached_code _ _ _ _ Visit),<-(reached_code _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(reached_domain _ _ _ _ Visit),(reached_domain _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(owned_auth_state gate tab stop Hp Al (proj2 Size) ltac:(lia) Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(finished_bind_to_frame raised root start gate outer (strlit "vz") One _ _ _ ret C
(evm_safe_callee_sound 2 _ zero_safe) Visit Tail)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & RunIf & Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in *.
rewrite C in Look.
pose proof(arithmetic_reader_sound 2 _ zero_reader vs p ls rt Look (set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv & _ & Bv' & _).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:heap_ptr_at v stop)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Sv:auth_table_state v tab).
{ apply(auth_state_frame gate v tab State ltac:(lia) Dv Bv').
intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Loc by discriminate;exact Lm).
assert(Wv:has_word v(strlit "written")tab)by(unfold has_word;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v recipient_read=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(increment_eval _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold gas_cell in Recipient;rewrite Mem,Keep in E0 by(left;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as <-;reflexivity. }
destruct(finished_optional_recipient root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia) Next RunIf)
as(z & At & End & Lz & Sz & Gz & Dz & Bz & (hv & hz & Pv & Pz & Growth) & Kept).
unfold heap_ptr_at in Hv,Pv;rewrite Hv in Pv;injection Pv as <-.
pose proof Sz as(h & ar & Ph & Az & Hz & _);unfold heap_ptr_at in Ph,Pz;rewrite Pz in Ph;injection Ph as <-.
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:authorization_catalog_names s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(registered_scan_message_field s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia) ltac:(lia) ltac:(lia)
M (proj1 Gr)(proj2 Gr) Own H Pz Az ltac:(lia) G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End QbsS.

Module QZa.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Import extra.
Import QxD QabA Qhx QcU.
Import Qbs Qbg QVw Qt8 Qbl.
Import QbsS.
Local Opaque evaluate guest_table.
Definition after_set_for:=match before_set_for with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:before_set_for=DecCall(strlit "set_for")One(strlit "htab_new")authorization_table_args after_set_for.
Proof. reflexivity. Qed.
Local Opaque after_set_for.

Theorem fresh_authorization_pair {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop gate last te ben,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in gate prefix_base written 20 24 second /\created_table gate second stop 20 24 /\scan gate /\written_frame s gate written /\
reached root start after_set_for gate /\evaluate(after_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(before_second_table root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)
as(tab & gate & outer & te & ben & H & State & Sg & (Names & D & B & Grow & Keep) & At & Tail & Frame & Tv & Bv & W & Lm & Lt & Lb).
assert(Mg:mapped gate).
{ split;[rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Rec as(ptr & Lower & Upper & _).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(authorization_table_binding root start gate outer (strlit "set_for") after_set_for raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second & stop & z & last & Hp & Sf & New & Sz & Atz & End & Fz & Nz & Loc & Kept).
pose proof New as(Pz & Az & Size & _).
pose proof(state_in_of gate prefix_base tab 20 24 second State Base ltac:(lia) Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(reached_domain _ _ _ _ Atz),(reached_domain _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:table_state_in z prefix_base tab 20 24 second).
{ refine(state_in_frame gate z _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dz Bz _ _).
- intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & Ct & _ & Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+ exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+ intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End QZa.

Module Qan4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFW QcC Qc2 QhN Qis QgY QcG Qbc Qav Qak Qax QG QQ QN QT QJ Qaf Qan Qaif Qbw QaX Qeh Qar QaH Qhx Qlu Qbbp QjZ QU Qdy Qab Qc8 QcU.
Open Scope N_scope.
Local Opaque evaluate.

Import QaaP Quf QxD QVw QZa Q7l Qac Qad.
Theorem second_constructor_pair input ctxt s0 k s b ls rt rv fin written:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start before_set_for s ->
auth_table_state s written ->sourceBase<=w2n written ->has_word s(strlit "written")written ->
QJ.entry_call s(strlit "htab_new")authorization_table_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin) in
exists second,rv=ValWord second /\w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall(strlit "set_for") One(strlit "htab_new")authorization_table_args after_set_for) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(second & Ptr & Base2 & High & Align).
destruct(authorization_table_entry s b ls rt(proj1 Ms)Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & stop & New).
pose proof New as(End & Al & Size & _).
pose proof(state_in_of s prefix_base written 20 24 second State Base ltac:(lia) Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & _ & _ & Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:table_state_in gate prefix_base written 20 24 second).
{ refine(state_in_frame s gate _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dom Byte _ _).
- intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(constructor_heap_prefix (set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(authorization_tables_initial gate written second stop Base Order Old New)|]]].
unfold gate,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End Qan4.

Module QahH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Definition recipient_key_below {F}(en:state 64 F):=forall u tab value,
lreach deleg_body en(Seq optional_recipient before_set_for)u ->has_word u(strlit "written")tab ->
eval u recipient_read=Some value ->exists ptr,value=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab.

Lemma optional_recipient_prefix {F}(s t:state 64 F) tab:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->
(forall v,eval s recipient_read=Some v ->exists ptr,v=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab) ->
evaluate(optional_recipient,s)=(None,t) ->has_word t(strlit "written")tab /\auth_table_state t tab.
Proof.
intros M State W Keys Opt;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qau.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr & -> & Lo & Hi).
destruct(authorization_table_insert s t tab ptr _ M W R Lo Hi State Opt)as(Sv & _ & Names & _).
split;[unfold has_word;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as <-;auto.
Qed.

Theorem reached_local_pair input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->lreach deleg_body en site s ->
calls_here site(strlit "htab_set")xs ->sender_setter site=false ->recipient_setter site=false ->
recipient_key_below en ->exists gate written second,
lreach deleg_body en after_set_for gate /\lreach after_set_for gate site s /\
w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.

destruct(reached_written_table input ctxt s0 k en site s xs D Root
Lex Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Sender|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }

destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & Opt & P4 & R4)]];[notsite Here| |].
{ unfold optional_recipient in At;destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P3))as Mc.
destruct(optional_recipient_prefix cond u tab Mc Sc Wc (fun v E=>Keys cond tab v P3 Wc E) Opt)as(Wu & Su).
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> & _)|(body & ls & rt & bound_value & fin & Enter & Run & _ & P5 & R5)];[notsite Here|].
destruct(second_constructor_pair input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second & Id & Order & Pair & First & Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End QahH.

Module Qcl8.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfo QaA QbP Qad QFW QcC Qae Qc2 QU QT QN QJ Qan Qaf Q3F QaU QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbp0 QZ QGu QbK QbS QpL Qak Qao QdM.
Local Opaque guestAst guest_table.


Import lemmas.
Import QaG1 QaPL QbMo Q8p Q9g Qaa Qa7 Qc8 QlH QkA Qod Qut.

Import QbeM QQr QRG Q3o Qqf QGI Qbv QqD Qs4 Qab Qb5 Qav QC9 Qoj QQ.

Import QarN QavT QaAg.

Import QbW6 Qp2 Qdy QuE.

Import Quy QBQ QoG Qfx QaFO QaEN Quj QaE.
Local Opaque evaluate guest_table guestAst.

Import Qasw Qhl QbcX Qba QcS QaL Qbl Qbp Qass Qbbc.
Definition journal_suffix del:=Dec(strlit "klen")One journal_key_length(copied_key_before(journal_record_for del)).
Lemma journal_suffix_store {F}(en u:state 64 F) del hp log count tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=w2n addr ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply lreach_dec_inv in L;destruct L as[[Eq _]|(vv & Read & Sh & L)];[discriminate Eq|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[discriminate Eq|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qfo.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & _).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.
apply(lexical_journal_record after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold has_word;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End Qcl8.

Module QxN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QfE QT Qah Qax QaV QhN Qbb QaE Qbr Qbc QcG QQ QgY Qaf QJ QN QFW QG Qis Qad Qae.

Open Scope N_scope.

Local Definition journal_entry_mark (p:prog 64):bool:=
match p with
| DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
| _=>false
end.

Local Definition remove_journal_callers allowed:=
filter(fun d=>cut_entry tail_marker journal_entry_mark (fun f=>
existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.

Local Fixpoint before_journal_functions fuel allowed:=
match fuel with O=>allowed | S n=>before_journal_functions n(remove_journal_callers allowed) end.

Local Definition before_journal_names:=Eval vm_compute in
List.map fst(before_journal_functions 12 (filter(fun d=>safe_before_init(fst d))(functions guestAst))).
Local Definition before_journal_name f:=existsb(fun n=>bool_decide(f=n))before_journal_names.

Local Example journal_entry_checks:
forallb(excluded_entry journal_entry_mark QhN.writer_family)(functions guestAst)=true /\
forallb(excluded_entry journal_entry_mark init_only)(functions guestAst)=true /\
excludes_site journal_entry_mark init_only first_initializer=true /\
forallb(cut_entry tail_marker journal_entry_mark before_journal_name)(functions guestAst)=true /\
before_cut tail_marker journal_entry_mark before_journal_name QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_bodies_marked:
journal_entry_mark(function_body guestFn_jset)=true /\
journal_entry_mark(function_body guestFn_jdel)=true /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jset)=false /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Theorem reached_journal_entry_layout {F}(start s:state 64 F) body:
mapped start ->base_addr start=n2w sourceBase ->
(body=function_body guestFn_jset \/body=function_body guestFn_jdel) ->
reached QG.entry_call start body s ->
exists hp log,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
w2n log+journal_bytes<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked & DeleteMarked & SetCut & DeleteCut).
destruct journal_entry_checks as(Writers & Init & First & Closed & Good).
assert(Mark:journal_entry_mark body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:before_cut tail_marker journal_entry_mark before_journal_name body=false)
by(destruct Kind as[->| ->];assumption).
destruct(source_heap_region start s journal_entry_mark body Map Base Writers Init
eq_refl eq_refl First Mark At)as(hp & Heap & _ & Hi & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Map)Good Bad At)
as(q & st & Q & Prefix & Suffix).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_journal start st Map Base Prefix)
as(buf & log & stop & (_ & J & Cap & _) & _ & Bounds).
pose proof(path_code _ _ (proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End QxN.

Module QaQK.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfo QaA QbP Qad QFW QcC Qae Qc2 QU QT QN QJ Qan Qaf Q3F QaU QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbp0 QZ QGu QbK QbS QpL Qak Qao QdM.
Local Opaque guestAst guest_table.


Import lemmas.
Import QaG1 QaPL QbMo Q8p Q9g Qaa Qa7 Qc8 QlH QkA Qod Qut.

Import QbeM QQr QRG Q3o Qqf QGI Qbv QqD Qs4 Qab Qb5 Qav QC9 Qoj QQ.

Import QarN QavT QaAg.

Import QbW6 Qp2 Qdy QuE.

Import Quy QBQ QoG Qfx QaFO QaEN Quj QaE.
Local Opaque evaluate guest_table guestAst.

Import Qasw Qhl QbcX QaL Qbl Qbp Qass Qbbc.

Import Qcl8 QxN.
Definition journal_root (del:bool):=function_body(if del then guestFn_jdel else guestFn_jset).
Definition journal_guard_for (del:bool):=if del then delete_guard else journal_guard.
Definition journal_guarded del:=Seq(journal_guard_for del)(journal_suffix del).
Definition after_old (del:bool):=if del then Seq delete_if_missing(journal_guarded true) else journal_guarded false.

Lemma journal_guard_store {F}(en u:state 64 F) del hp log tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n addr ->has_word en(strlit "t")tab ->
FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_guarded del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Guard & L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en /\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ C Cap Guard)|exact(guard_has_room _ _ _ C Cap Guard)]. }
destruct Gr as(-> & n & N & Room).
exact(journal_suffix_store en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.

Lemma present_delete_skip {F}(s t:state 64 F):evaluate(delete_if_missing,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;
destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;
[rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem initialized_journal_store input ctxt s0 k del en u tab addr de dv dst v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(journal_root del)en ->has_word en(strlit "t")tab ->scratchStart<=w2n addr ->
lreach(journal_root del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct(reached_journal_entry_layout start en (journal_root del) M (declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(hp & log & Hp & Hi & Log & J & Cap).
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];[discriminate Eq|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.
assert(Lex:lreach(journal_guarded del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[Eq _]|[L|(st & Skip & L)]];[discriminate Eq|sfree L|rewrite(present_delete_skip _ _ Skip)in L;exact L]. }
apply(journal_guard_store a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
- unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite Gl;exact Cap.
- change(w2n log+journal_bytes<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaQK.

Module QbMr.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL QcA Qao QaA QaU Qa0.
Import Qoi QaE QaG QZ Qae QaI.
Import Quy Qasw QBQ QoG Qcl8 Qfx QaQK QxN Qa7 QkA Qc8 Qdy QdS QAl Qan.

 
Lemma reached_journal_stores {F}(s u:state 64 F)fields tail slot site f args:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (v:state 64 F) off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->
lreach(journal_store_list fields tail)s site u ->calls_here site f args ->
exists z,lreach tail z site u /\locals z=locals s /\globals z=globals s /\
memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[journal_store_list fold_right]in Path.
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Write & Tail)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals v=locals s /\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH v (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H)) Tail Here)as(z & At & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.

Import Qp0.
Definition publication(del:bool):=if del then publish_delete else publish_journal.
Definition mutation_name(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition mutation_args(del:bool):list(exp 64):=
[Var Local(strlit "t");Var Local(strlit "key")]++(if del then []else[Var Local(strlit "value")]).
Lemma publication_call {F}(s u:state 64 F) del site f args:
lreach(publication del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\memory u=memory s /\locals u=locals s /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(mutation_name del)(mutation_args del))(panLang.Return(Const(n2w 0)))))s site u)in Path
|| (destruct del;cbn[publication publish_delete publish_journal]in Path).
all:apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Step & Path)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(global_assign_effect _ _ _ _ Step)as(val & _ & ->);
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & _ & L)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? & Edge & _)];[|inversion Edge];
destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.

Lemma reached_journal_record {F}(s u:state 64 F)del log n tab key x y site f args:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_record_for del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
set(slot:=journal_slot log n)in *.
set(fields:=if del then delete_fields else journal_fields).
assert(Form:journal_record_for del=Dec(strlit "r")One journal_slot_exp(journal_store_list fields(publication del)))
by(destruct del;reflexivity).
rewrite Form in Path;apply lreach_dec_inv in Path;destruct Path as[[-> _]|(v & Read & _ & Path)];[contradiction|].
rewrite(journal_slot_eval s log n J N)in Read;injection Read as <-.
set(en:=set_var(strlit "r")(ValWord slot)s)in *.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)
by(unfold fields;destruct del;intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];
cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;
first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(reached_journal_stores en u fields(publication del)slot site f args Sizes ltac:(lia)
ltac:(apply bind_same)Types Path Here)as(z & At & L & G & _ & _ & W).
destruct(publication_call z u del site f args At Here)as(-> & -> & Mem & Loc & Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold has_word;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold journal_record_cells;lia.
Qed.
End QbMr.

Module Qdi5.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfo QaA QbP Qad QFW QcC Qae Qc2 QU QT QN QJ Qan Qaf Q3F QaU QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbp0 QZ QGu QbK QbS QpL Qak Qao QdM.
Local Opaque guestAst guest_table.


Import lemmas.
Import QaG1 QaPL QbMo Q8p Q9g Qaa Qa7 Qc8 QlH QkA Qod Qut.

Import QbeM QQr QRG Q3o Qqf QGI Qbv QqD Qs4 Qab Qb5 Qav QC9 Qoj QQ.

Import QarN QavT QaAg.

Import QbW6 Qp2 Qdy QuE.

Import Quy QBQ QoG Qfx QaFO QaEN Quj QaE.
Local Opaque evaluate guest_table guestAst.

Import Qasw Qhl QbcX Qba QcS QaL Qbl Qbp Qass Qbbc.
Import QbMr Qcl8 QaQK QxN Qdy QdS.

Definition mutation_frame {F}(en u:state 64 F)hp log tab del f args:=
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
exists next,heap_ptr_at u next /\w2n hp<=w2n next<=w2n heap_limit /\journal_write_frame en u hp next log.

Lemma suffix_mutation_frame {F}(en u:state 64 F)del hp log count tab x y site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply lreach_dec_inv in L;destruct L as[[-> _]|(vv & Read & Sh & L)];[contradiction|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[-> _]|[L|(after & Copy & L)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Inv;
destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qfo.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.

assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:has_word after(strlit "t")tab)by(unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:has_word after(strlit "kc")hp)by(unfold has_word;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))
by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(reached_journal_record after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)
as(-> & -> & Tu & Hu & W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(heap_next hp bytes);split;[unfold heap_ptr_at;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.

Import QQO Qax Qbc.
Definition update_marker(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition journal_children:=Eval vm_compute in fwd_iter 24(callees(journal_root false)++callees(journal_root true)).
Definition journal_child f:=existsb(fun k=>bool_decide(f=k))journal_children.
Example journal_child_checks:
forallb(excluded_entry update_marker journal_child)(functions guestAst)=true /\
forall del,forallb journal_child(callees(journal_root del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.

Theorem journal_mutation_frame {F}(en u:state 64 F)del hp log tab site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=dimword 64 ->has_word en(strlit "t")tab ->
reached(journal_root del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & ls & rt & Lex & Call & Entry & Path)].
2:{ destruct journal_child_checks as(Closed & Children).
pose proof((proj1(forallb_forall _ _))(Children del) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof(excluded_reach update_marker journal_child Closed body (set_locals ls(dec_clock st)) _ _ Cs
(excluded_body update_marker journal_child Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;
assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];
[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.

assert(Guard:lreach(journal_guarded del)a site u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[-> _]|[L|(st & Skip & L)]];[contradiction| |rewrite(present_delete_skip _ _ Skip)in L;exact L].
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply lreach_seq_inv in Guard;destruct Guard as[[-> _]|[Cut|(st & Check & Cut)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a /\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ Ca CapA Check)|exact(guard_has_room _ _ _ Ca CapA Check)]. }
destruct Gr as(-> & n & N & Room).
assert(Ha:heap_ptr_at a hp)by(unfold heap_ptr_at;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:has_word a(strlit "t")tab)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(suffix_mutation_frame a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta
ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Cut Here Kind)
as(-> & -> & Tu & next & Ptr & Bound & Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End Qdi5.

Module QcRg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qpl QN QT QJ Qaf QG Qaa Qbm Qax QaV QqV QhN QgY QgW Qbc Qae QQ Qan Qao QU Qat Qah QbR QcC QaxD QhR Qav Qak Qaaj QbK Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qmv Qa7 Qdy QaAg QFW Q3o.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qc8.
Import QauF QrX QbK Qaaj Qad QarN.

Import QEp Quj Qp2 Qlu Qhk Qpp QaH Qeh QaX Qar QbE QZ QQr QbeM Qod Q8p Q9g.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem delete_writes_below_scratch {F}(s:state 64 F) args b ls rt addr r:
code s=guest_table ->QJ.entry_call s(strlit "htab_del")args b ls rt ->
del_ready(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hd_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & h & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qpp.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_del") args _ ls rt (table_address r) addr _ _ dst v
ltac:(right;left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* destruct(del_sites en u r _ _ dst Ready L Hdr Dest)as(Ar & Range).
apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(arrays_miss (table_address r) _ _ _ addr dst Ar);[unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia|exact Range].
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_del) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QcRg.

Module QcRh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qpl QN QT QJ Qaf QG Qaa Qbm Qax QaV QqV QhN QgY QgW Qbc Qae QQ Qan Qao QU Qat Qah QbR QcC QaxD QhR Qav Qak Qaaj QbK Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qmv Qa7 Qdy QaAg QFW Q3o.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qc8.
Import QauF QrX QbK Qaaj Qad QarN.

Import QEp Quj Qp2 Qlu Qhk Qpp QaH Qeh QaX Qar QbE QZ QQr QbeM Qod Q8p Q9g.
Import Qbbp.
Definition alloc_writer f:=bool_decide(f=strlit "htab_new_leaf" \/ f=strlit "htab_new_internal").
Definition insertion_allocation_sites {F}(en:state 64 F)addr:=
forall p st f xs b loc sh,lreach(function_body guestFn_htab_set)en p st ->calls_here p f xs ->
alloc_writer f=true ->QJ.entry_call st f xs b loc sh ->
table_writes_separate b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>alloc_writer f || checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem insertion_writes_below_scratch {F}(s:state 64 F) args b ls rt addr hp r:
code s=guest_table ->QJ.entry_call s(strlit "htab_set")args b ls rt ->
set_ready(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->
insertion_allocation_sites(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & _ & _ & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qpp.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_set") args _ ls rt (table_address r) addr _ _ dst v
ltac:(left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes (or_intror High) _ L Hdr Dest).
unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia.
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_set) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QcRh.

Module QcyV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFW QN QT QJ Qaf Qan Qaa Qae QbK Qab QQ QG Qp2 Q8p Q9g Qa7 Qpp Qao QarO QQr QasV Qad QZ Qdy Qc8 QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition header_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma header_body_separate {F}(s:state 64 F) f args b ls rt tab addr:
In f hfams ->code s=guest_table ->QJ.entry_call s f args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->
scratchStart<=w2n addr ->forallb header_stmt(subs b)=true ->
(forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->calls_here p g xs ->
QJ.entry_call st g xs body loc sh ->table_writes_separate body(set_locals loc(dec_clock st))addr) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(htab_header_misses s u f args b ls rt tab addr _ _ dst v Family C Enter T
_ _ L Site Dest Value).
+ right;lia.
+ change scratchStart with (w2n heap_limit)in Fit;pose proof(w2n_lt heap_limit);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).
Example grow_writer_checks:forallb header_stmt(subs grow_body)=true /\
forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") || checked_writer_sites(fun _=>false)(fun _ _=>true) 10 p f)
(callees grow_body)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem initialized_growth_writes input ctxt s0 k s args b ls rt (tab keys nodes order:word 64) cap stride addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->has_word en(strlit "t")tab ->
gas_cell en tab 80=panSem.Word(n2w cap) ->gas_cell en tab 8=panSem.Word(n2w stride) ->
array_ranges tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At T Cap Stride (Head & Nodes & Ord) Keys High.
assert(C:code s=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(grow_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_grow") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p) g (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(reached_bulk_copy st xs body loc sh addr (lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(table_grow_copy_bulk en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+ intros w [->|[->| ->]];lia.
+ intros nm shape a tail u Alloc.
destruct(initialized_allocation_room input ctxt s0 k nm shape a tail u D
(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) grow_body en addr C ltac:(intros;discriminate)
10 p st g xs body loc sh(lreach_reached _ _ _ _ Lex)Here Read Entry).
Qed.
End QcyV.

Module QcyW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcV Qdy QT QU Qkb QcF Qlr QQ Qan QJ QdS Qa7 QN Qaa QG QY Qad Qab Qd7 Qai Q3A Qss.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).

Lemma new_node_growth_state {F}(en caller:state 64 F) tab:
has_word en(strlit "t")tab ->lreach node_body en grow_call caller ->
has_word caller(strlit "t")tab /\memory caller=memory en.
Proof.
intros T At;rewrite new_node_shape in At.
pose proof(lreach_lkeep(strlit "t")node_body en grow_call caller eq_refl
ltac:(now rewrite new_node_shape))as Same.
split;[unfold has_word;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(v & _ & Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Left|(m & Test & Next)]];[discriminate Bad| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Left(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(ifskip_none _ _ _ _ Test)as(w & _ & [(_ & Free)|(_ & ->)]);[exfalso;eapply free_arm_exits;exact Free|].
unfold after_free in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad & _)|(u & _ & Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad & _)|[Left|(z & _ & Rest)]];[discriminate Bad| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rest(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(lreach_if _ _ _ _ _ _ Left)as[(Bad & _)|(flag & _ & Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply lreach_plain2 in Branch;destruct Branch as(_ & ->);reflexivity.
- pose proof(allcalls_reach _ _ _ _ _ _ Branch(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End QcyW.

Module QcRi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QFW QN QT QJ Qaf Qan Qaa Qae QbK Qab QQ Qp2 Q8p Q9g Qa7 Qpp Qao QarO QQr QasV Qad QZ Qdy Qc8 QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcyV Qss QcyW Qkb QEp QcV QcF QdS.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Definition is_call (p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma node_callee p f xs:In p(subs node_body) ->calls_here p f xs ->
p=grow_call /\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:is_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;reflexivity).
assert(I:In p(filter is_call(subs node_body)))by(apply filter_In;auto).
change(In p [grow_call])in I;destruct I as[<-|[]];cbn[calls_here]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem initialized_node_writes input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _ & Keys & _) & Header & _).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C nn_lookup Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_new_node") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(node_callee p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(new_node_growth_state en st tab T Lex)as(Tst & Same).
pose proof(lreach_code _ en _ st C Lex)as Cst.
pose proof(hfam_t_value st(strlit "htab_grow")(strlit "t")[] body loc sh ltac:(cbn;tauto) Cst Entry)as Arg.
assert(Inside:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex)) Here Entry _ _(reached_root _ _)).
apply(initialized_growth_writes input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold has_word in *;now rewrite Arg.
- change(gas_cell st tab 80=panSem.Word(n2w cap));unfold gas_cell;rewrite Same;exact(proj2(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))).
- change(gas_cell st tab 8=panSem.Word(n2w stride));unfold gas_cell;rewrite Same;exact(proj2(Header 8 _ (or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End QcRi.

Module QcRj.
Import QxW.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qa8 QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QsI.
Import QcF QF3.
Import Qa1 Qgz.
Import Q1i QCy QlF Qfo Qkw Qad QcV Qba.
Import Parameters.
Import Qan QJ Qa7 QauF Q3A QdS Qdy Qjq Qgf.
 
Theorem new_leaf_copy_after_node {F}(s u:state 64 F) q f args tab size stride pos:
has_word s(strlit "t")tab ->
(forall b ls rt id z,QJ.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->
exists actual ks ns ord capacity,id=ValWord actual /\ leaf_array_layout z tab actual size stride ks ns ord pos capacity) ->
lreach(function_body guestFn_htab_new_leaf)s q u ->calls_here q f args ->bulk_f f=true ->bulk_heap u f args.
Proof.
intros T Post R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold function_body in R;cbn[guestFn_htab_new_leaf body]in R.
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & id & z & En & Node & Sh & R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual & ks & ns & ord & capacity & -> & Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "n")actual)by exact(bind_same _ _ _).
destruct Layout as(Ranges & Ix & Bound & KLow & Room & Small & Len & Str & Key & Nodes & Count & Ord).
 
destruct(QxW.tdecl _ _ _ _ _ _ _ _ _(Qa7.lr0 _ pre)R1)as[(-> & _)|(v1 & E1 & _ & R2)];[notsite Here|].
change(eval pre(table_arg 0)=Some v1)in E1;rewrite(header_read_at _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as <-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:has_word one(strlit "t")tab)by(apply bind_other;[discriminate|exact Tp]).
destruct(QxW.tdecl _ _ _ _ _ _ _ _ _(Qa7.lr0 _ one)R2)as[(-> & _)|(v2 & E2 & _ & R3)];[notsite Here|].
change(eval one(table_arg 8)=Some v2)in E2;rewrite(header_read_at _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as <-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:has_word two(strlit "t")tab)by(apply bind_other;[discriminate|exact T1]).
assert(I2:has_word two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply bind_other;[discriminate|]);exact Ip).
assert(S2:has_word two(strlit "stride")(n2w stride))by exact(bind_same _ _ _).
assert(K2:has_word two(strlit "klen")(n2w size))by(apply bind_other;[discriminate|exact(bind_same _ _ _)]).
 
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[Rl|(w & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply lreach_plain2 in Rl;destruct Rl as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as <-.
assert(D:eval two leaf_copy_dest=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold leaf_copy_dest;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two leaf_copy_dest=Some(ValWord d))in A1;rewrite D in A1;injection A1 as <-.
destruct Ranges as(NLow & NRoom & ORoom);change(w2n heap_limit)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End QcRj.

Module Qdi6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QFW QN QT QJ Qaf Qan Qaa Qae QbK Qab QQ Qp2 Q8p Q9g Qa7 Qpp Qao QarO QQr QasV Qad QZ Qdy Qc8 QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcyV Qss QcyW Qkb QcV QcF QdS.

Import QcRi QcRj QarO Q3A QauF QlF Qfo QlH QEp.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition alloc_body leaf:=function_body(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition alloc_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de || bc_de de|StoreByte _ _=>false|_=>true end.
Lemma alloc_checks leaf:forallb alloc_stmt(subs(alloc_body leaf))=true /\
forall (p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf && bool_decide(f=strlit "memcpy")))
(callees(alloc_body leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma alloc_node_origin {F} leaf(en st:state 64 F)p xs:
lreach(alloc_body leaf)en p st ->calls_here p(strlit "htab_new_node")xs ->
st=en /\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[alloc_body function_body guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;
apply lreach_deccall_inv in Lex;destruct Lex as[[-> ->]|(bd & ls & rt & val & z & _ & _ & _ & _ & Tail)];
try solve [cbn[calls_here]in Here;destruct Here as[_ <-];split;reflexivity];
pose proof(allcalls_reach _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem initialized_allocation_writes input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _) & _).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=alloc_body leaf).
{ destruct(halloc_lookup(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps & rf & Fn).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(alloc_store_layout_high en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qpp.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & bd & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(alloc_checks leaf)) _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+ refine(htab_header_misses s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
* right;change(w2n heap_limit)with scratchStart in Ord;lia.
* pose proof(w2n_lt heap_limit);lia.
+ destruct leaf;[exact(leaf_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)|
exact(int_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(alloc_checks leaf) p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:table_writes_separate bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(alloc_node_origin leaf en st p xs Lex Here)as(-> & ->).
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_ & Child).
exact(initialized_node_writes input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr
D Entry (call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)) Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(reached_bulk_copy st xs bd loc sh addr(lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(new_leaf_copy_after_node en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> & Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx & ks & ns & ord & capacity & Ret & Lay & _).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qdi6.

Module QcRk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QFW QN QT QJ Qaf Qan Qaa Qae QbK Qab QQ Qp2 Q8p Q9g Qa7 Qpp Qao QarO QQr QasV Qad QZ Qdy Qc8 QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QcyV Qss QcyW Qkb QcV QcF QdS.

Import QcRi QcRj QarO Q3A QauF QlF Qfo QlH.
Import QcRh QaH QZ Qdi6 Qlu Qbbp QEp.
Theorem initialized_high_insertion input ctxt s0 k s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->scratchStart<=w2n addr ->
(exists hp r,set_ready en hp r) ->table_writes_separate b en addr.
Proof.
intros D start Enter en At High (hp & r & Ready).
pose proof Ready as(M & T & _).
pose proof(proj1 M)as C.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
pose proof(Qpp.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(insertion_writes_below_scratch s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(set_node_ready en hp r Ready)as(pos & next & live & slots & Rd & _).
pose proof Rd as(_ & _ & ((Head & NR & Ord) & _) & _ & _ & Floor & _).
apply bool_decide_spec in Writer.
destruct(set_alloc_sites en st hp r(n2w 0)p f xs body loc sh Ready Shapes
ltac:(change(w2n(n2w 0:word 64))with 0;lia)
ltac:(unfold arrays_apart;change(w2n(n2w 0:word 64))with 0;split;left;lia) Lex Here Writer Entry)
as(tab & keys & nodes & order & position & size & stride & capacity & free & n & heap & Child & _).
assert(Origin:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->];
[exact(initialized_allocation_writes input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|
exact(initialized_allocation_writes input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End QcRk.

Module Qa8d.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfo QaA QbP Qad QFW QcC Qae Qc2 QU QT QN QJ Qan Qaf Q3F QaU QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qbp0 QZ QGu QbK QbS QpL Qak Qao QdM.
Local Opaque guestAst guest_table.


Import lemmas.
Import QaG1 QaPL QbMo Q8p Q9g Qaa Qa7 Qc8 QlH QkA Qod Qut.

Import QbeM QQr QRG Q3o Qqf QGI Qbv QqD Qs4 Qab Qb5 Qav QC9 Qoj QQ.

Import QarN QavT QaAg.

Import QbW6 Qp2 Qdy QuE.

Import Quy QBQ QoG Qfx QaFO QaEN Quj QaE.
Local Opaque evaluate guest_table guestAst.

Import Qasw Qhl QbcX QaL Qbl Qbp Qass Qbbc.

Import Qcl8 QxN.

Import QaQK QarO QjZ Qc8 QauF.
Definition journal_name (del:bool):=if del then strlit "jdel" else strlit "jset".
Definition table_update f:=bool_decide(f=strlit "htab_set" \/ f=strlit "htab_del").
Definition table_update_sites {F} root(en:state 64 F)addr:=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->QJ.entry_call s f args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Definition journal_params(del:bool):list(varname*shape):=
[(strlit "t",One);(strlit "key",One)]++ (if del then [] else [(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP guest_table(journal_name del)=Some(journal_params del,(journal_root del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=journal_root del /\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition journal_read_call f:=member_name(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "htab_get")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "trap_with")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>journal_read_call f || table_update f ||
bool_decide(f=strlit "memcpy"))(callees(journal_root del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.

Theorem journal_update_writes input ctxt s0 k del p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->calls_here p(journal_name del)args ->
QJ.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->
table_update_sites (journal_root del)(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs & Av & L & _);injection Av as <-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")a C Enter (jname_declaration del)
eq_refl eq_refl)as(tab & -> & _ & T).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in *.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(site & st & f & xs & body & loc & sh & Lex & Call & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v;exact(initialized_journal_store input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(journal_root del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(lreach_reached _ _ _ _ Lex)as Site.
pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex) Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del) f In)as Class.
assert(S:table_writes_separate body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (journal_root del) en addr C _ 12
site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold journal_read_call,member_name in Read;apply existsb_exists in Read as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd & G).
exact(initialized_bulk_copy input ctxt s0 k (journal_name del) en site st xs body loc sh addr D G
ltac:(now rewrite Bd) ltac:(now rewrite Bd) Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.

Import QcRg QcRh QcRk Qlu.
Definition journal_table_layouts {F} root(en:state 64 F):=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->QJ.entry_call s f args b ls rt ->
if bool_decide(f=strlit "htab_del") then exists r,del_ready(set_locals ls(dec_clock s))r
else exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Lemma journal_table_layouts_sound input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->table_update_sites root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Origin Visit)Here Enter) High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r & Ready).
exact(delete_writes_below_scratch s args b ls rt addr r (path_code _ _ C _ _ Visit) Enter Ready High).
Qed.

Theorem initialized_journal_sites input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->
forall site s f args b ls rt,reached root en site s ->calls_here site f args ->nonce_journal_call f=true ->
QJ.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(journal_table_layouts_sound input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(journal_update_writes input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _
(reached_trans _ _ _ _ _ _ Inside Visit) Call Kind Entry). }
unfold nonce_journal_call,member_name in Class;apply existsb_exists in Class as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End Qa8d.

Module QbsT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdi5 QbMr Qa8d QaQK QxN QaE Qfx QG QQ QN QT Qab Qav Qak QJ Qaf QaH Qbh Qjm Qar Qam Qad Qlu Quj Qbbp Qae QU QjZ Qbg.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_target_layout {F}(en:state 64 F):=exists hp log r,
heap_ptr_at en hp /\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
has_word en(strlit "t")(table_address r) /\reusable_instance_ready en hp r /\
forall base size,instance_segments r base size ->segment_apart log journal_bytes base size.

Theorem journal_target_updates input ctxt s0 k del en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(journal_root del)en ->journal_target_layout en ->
journal_table_layouts(journal_root del)en.
Proof.
intros D start Origin(hp & log & r & Hp & J & T & Row & Apart) site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(reached_journal_entry_layout start en (journal_root del) M(declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(h & log' & H' & Hi & Log & J' & Cap).
unfold heap_ptr_at in H',Hp;rewrite Hp in H';injection H' as <-;rewrite J in J';injection J' as <-.
unfold table_update in Kind;apply bool_decide_spec in Kind.
destruct(journal_mutation_frame en s del hp log (table_address r) site f args (proj1 Me) Hp Hi J Cap
ltac:(pose proof(w2n_lt heap_limit);lia) T Visit Here Kind)as(-> & -> & Named & next & Ptr & Bound & Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:reusable_instance_ready entry next r).
{ destruct Row as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame en entry hp next (table_address r)(table_bytes r)(table_stride r)(table_lanes r)
(table_arrays_at r) Contents (proj1 Bound) Width eq_refl (eq_trans(proj2 Ms)(eq_sym(proj2 Me)))
(reached_byte_order _ _ _ _ Visit) _).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];
pose proof(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide base size Seg)as(_ & _ & End);
change(memory s a=memory en a);apply Frame;unfold contained_word in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:has_word entry(strlit "t")(table_address r)).
{ destruct del;cbn[mutation_name mutation_args]in Enter;
[destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hd_lookup eq_refl eq_refl)as(w & _ & V & N)|
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hs_lookup eq_refl eq_refl)as(w & _ & V & N)];
change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as <-;exact N. }
destruct del.
- change(exists r,del_ready entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,set_ready entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End QbsT.

Module QbnA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsT Qa8d QbMr QafA QagX Qoj QaQK QdM Qkq SiteEm Qa7 Qc8 QJ Qan Qaf QG QQ QT QN Qab Qlu Qdy.
Open Scope N_scope.
Local Opaque evaluate.

Definition forwarded_update (p:prog 64):=match p with
| panLang.Call _ f xs | DecCall _ _ f xs _ =>
bool_decide(f=strlit "htab_del") || match xs with
| Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t")
| _=>false end
| _=>false end.

Example delegation_update_scope:
forallb(fun f=>memb f sender_callees)(callees deleg_body)=true /\
forallb(fun g=>forallb(fun f=>memb f sender_callees)(callees(bodyof g)))sender_callees=true /\
forallb(fun p=>negb(forwarded_update p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=journal_name false \/ g=journal_name true) ||
forallb(fun p=>negb(forwarded_update p))(subs(bodyof g))) sender_callees=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem forwarded_journal_origin {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->forwarded_update site=true ->
exists del u,reached deleg_body en (journal_root del)u /\ lreach(journal_root del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A & B & No & Class).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbnA.

Module Qbp3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbnA QbsT Qa8d QafA QagX Qoj QaQK Qaa QJ Qan Qaf QG Quj QcRg Qlu Qdy Qc8 Qa7 QQ QN QT QarN.
Open Scope N_scope.
Local Opaque evaluate.

Definition authorization_table_inputs {F}(en:state 64 F):=
(forall del u,reached deleg_body en (journal_root del)u ->journal_target_layout u) /\
forall site s args b ls rt,reached deleg_body en site s ->calls_here site(strlit "htab_set")args ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Theorem authorization_table_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->authorization_table_inputs en ->journal_table_layouts deleg_body en.
Proof.
intros D start Root (Journal & Other) site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(forwarded_update site)eqn:Forward.
- destruct(forwarded_journal_origin en s site C Visit Forward)as(del & u & At & L).
exact(journal_target_updates input ctxt s0 k del u D(reached_trans _ _ _ _ _ _ Root At)(Journal del u At)
site s f args b ls rt (lreach_reached _ _ _ _ L) Here Kind Enter).
- unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+ destruct(sender_setter site)eqn:Sender.
* exact(sender_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
* destruct(recipient_setter site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(recipient_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+ destruct site;try contradiction;destruct Here as[-> _];discriminate Forward.
Qed.
End Qbp3.

Module QbXb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp3 QbnA QafA QagX Qkq SiteEm Qc8 Qa7 Qoj QJ Qan Qaf QQ QN QT Qaj.
Open Scope N_scope.
Local Opaque evaluate.

Definition remaining_set_args (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>
if bool_decide(f=strlit "htab_set") &&negb(forwarded_update p ||sender_setter p ||recipient_setter p)
then [xs] else []
|_=>[]end.
Definition delegation_nodes:=subs deleg_body++List.flat_map(fun g=>subs(bodyof g))sender_callees.
Definition delegated_set_arguments:=Eval vm_compute in List.flat_map remaining_set_args delegation_nodes.

Definition delegation_table_operand (x:exp 64):=
x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/
x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8 \/x=gas_load(strlit "ts")24 \/
x=gas_load(strlit "ts")40 \/x=gas_load(strlit "ev")168.
Example delegated_set_arguments_checked:
List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\delegation_table_operand x)delegated_set_arguments.
Proof.
repeat (apply List.Forall_cons;[eexists; eexists; eexists;split;[reflexivity|unfold delegation_table_operand;
repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.

Lemma in_concatenated_sites {A B}(f:A->list B)l x y:
List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.

Theorem remaining_setter_argument {F}(en s:state 64 F)site xs:
code en=guest_table ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
exists x key value,xs=[x;key;value] /\delegation_table_operand x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A & B & _).
assert(Node:List.In site delegation_nodes).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Visit)as[L|(g & Ig & Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(in_concatenated_sites (fun n=>subs(bodyof n))sender_callees g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map remaining_set_args delegation_nodes));apply(in_concatenated_sites remaining_set_args delegation_nodes site xs Node).
unfold remaining_set_args;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End QbXb.

Module Qb3J.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbnA QafA Qa8d Qa6T QaQK Qbgs Qkq SiteEm Qa7 Qc8 Qoj QJ Qan Qaf QG QdM QQ QT QN Qab Qlu Qdy QbY Qax Qao QjZ QU QaD Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import lemmas.
Definition delegation_jset_args (args:list(exp 64)):=match args with
| panLang.Load One(Op asm.Add[Var Global g;Const off])::_ => bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48))
| _=>false end.
Lemma delegation_field_arg x xs:delegation_jset_args(x::xs)=true ->
x=journal_table_field 16 \/x=journal_table_field 48.
Proof.
cbn[delegation_jset_args];intros K.
repeat lazymatch type of K with (match ?q with _=>_ end = true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];
match type of O with w2n ?off=_=>rewrite <-(n2w_w2n off),O end;reflexivity.
Qed.
Definition delegation_jset_site (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||delegation_jset_args xs
|_=>true end.
Example delegation_jset_check:
forallb delegation_jset_site(subs deleg_body)=true /\
forallb(fun g=>forallb delegation_jset_site(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegation_jset_slot {F}(en u:state 64 F)tx:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
exists tab,has_word u(strlit "t")tab /\(leaf_table_slot u tx 16 tab \/leaf_table_slot u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qa6T.journal_name Names Parents
deleg_body en u (journal_root false) C eq_refl eq_refl Visit eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
pose proof(path_code _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qa6T.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs (jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A & B & _);destruct delegation_jset_check as(R & All).
assert(Ok:delegation_jset_site p=true).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Prior)as[L|(g & Ig & Ip)].
- exact(proj1(forallb_forall _ _)R _ (lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig) _ Ip). }
assert(K:delegation_jset_args xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply delegation_field_arg in K.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 0%nat (strlit "t")x Cs Enter
(jname_declaration false)eq_refl eq_refl)as(tab & _ & V & T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(loaded_journal_slot s);assumption.
Qed.
End Qb3J.

Module QbgC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3J QbsT QaQK QJ Qaf QG Qoj QaQ Qajs Qaw QaH QaS Qae Qad Qan QaJ QU Qfx QaE QaD Qlu Qdy QQ QT QN Qar Qam.
Open Scope N_scope.
Local Opaque evaluate.

Theorem catalog_slot_row {F}(en:state 64 F)bs tx msg fence first owns tab:
runtime_tables_owning en bs tx msg fence first owns ->
runtime_catalog_slot en bs tx msg tab ->exists hp r,
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en hp r /\apart_from owns r.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & Fit & _ & _ & _ & _ & _ & _ & _ & B & T & W & Group & _)
(base & specs & spec & Which & Member & Slot).
assert(Row:exists r,List.In r ((old++fresh)++warm) /\table_address r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(catalog_member_address en bs _ _ spec tab B Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en tx _ _ spec tab T Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en msg _ _ spec tab W Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r & I & Address);destruct(proj1 Group r I)as(Ready & Apart).
exists hp,r;auto.
Qed.

Theorem journal_slot_layout {F}(en:state 64 F)bs tx msg fence first owns log tab:
runtime_tables_owning en bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->has_word en(strlit "t")tab ->
runtime_catalog_slot en bs tx msg tab ->journal_target_layout en.
Proof.
intros Tables Log G T Slot;destruct(catalog_slot_row en bs tx msg fence first owns tab Tables Slot)
as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.

Theorem delegated_jset_layout {F}(en u:state 64 F)bs tx msg fence first owns log:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
runtime_tables_owning u bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->journal_target_layout u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(delegation_jset_slot en u tx C Visit Ts)as(tab & Named & Slots).
apply(journal_slot_layout u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];
split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End QbgC.

Module Qamh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXb QbgC QaaP QafA QagX QbnA Qoj Qlu Qdy QQ QT QN QJ Qan Qaf QaQ Qajs Qaw QaH QaS QaJ QU QaD Qbbp Qaj QY Qcs Qa3 QjZ Qab Qhx QG.
Open Scope N_scope.
Local Opaque evaluate.

Definition setter_row_input {F}(s e:state 64 F)(x:exp 64):=match x with
|Var Local name=>exists tab lo,sourceBase<=w2n tab /\has_word s name tab /\table_state s lo tab 20 24
|_=>exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\
(x=gas_load(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->leaf_table_slot e msg 152 tab)
end.

Lemma loaded_global_slot {F}(s:state 64 F)g p off tab:
FLOOKUP(globals s)g=Some(ValWord p) ->eval s(gas_load g off)=Some(ValWord tab) ->leaf_table_slot s p off tab.
Proof.
intros G Read;destruct(table_field_loaded s g off _ Read)as(holder & w & Gl & Dom & Slot & E).
rewrite G in Gl;injection Gl as <-;injection E as <-;exact(conj Dom Slot).
Qed.

Theorem remaining_setter_rows {F}(en s:state 64 F)site xs b ls rt:
mapped en ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->
(forall x key value,xs=[x;key;value] ->setter_row_input s(set_locals ls(dec_clock s))x) ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(remaining_setter_argument en s site xs(proj1 M)Visit Here Fw S R)as(x & key & value & -> & Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter hs_lookup eq_refl eq_refl)
as(tab & _ & V & T).
set(e:=set_locals ls(dec_clock s))in *.
assert(Facts:exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\runtime_catalog_slot e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs & tx & msg & fence & first & owns & Tables & Warm);
exists bs,tx,msg,fence,first,owns;split;try exact Tables;
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
- exists bs,(block_rows++[account_index_table]),account_index_table;split;[auto|split;[apply List.in_or_app;right;now left|exact(loaded_global_slot s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs & tx & msg & fence & first & owns & Tables & Slot).
destruct(catalog_slot_row e bs tx msg fence first owns tab Tables Slot)as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End Qamh.

Module Qdi7.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QeR Qbt QcM Qg8 QJ Qaf Qan QbC Qag QN Qa7 QfP Qa4 QyL.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QlY QuT Qkq SiteEm Qc8.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem marked_lexical_invariant q t:
invariant_check leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->invariant_check leaf callee p=true /\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(join_lexical_paths _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lr0 _ _) Edge)Tail)as From.
destruct(IH From)as(Q & Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _ (lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _ (lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[invariant_check]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s (set_var x val s) eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(lexical_phrase_check root start P same leaf callee leaves calls p A s None u
(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s (dec_clock s) eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[invariant_check];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(lexical_phrase_check root start P same leaf callee leaves calls p B (dec_clock s) None u
(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s (dec_clock s) eq_refl Own)H2 Logic.I).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u (set_var key val(set_locals(locals s)u)) eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)
s body ls rt (Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End Qdi7.

Module Qapl.
Import Base.
Import panLang.
Import panSem panProps.
Import QlY QeR QJ Qaf Qag QQ Qaa QHT QN Qa7 QjU Qan Qab.
Import Qdi7 Qkq SiteEm Qc8 QbC.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables (leaf mark:prog 64->bool)(callee:funname->bool).
Theorem observed_marked_heap q t:
mapped start ->invariant_check leaf callee root=true ->
forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(mark q))(subs p))(subs root)=true ->
(forall p,leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start P p) ->
(forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args) ->
P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,memory_globals u=memory_globals s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,memory_globals t=memory_globals s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start /\be z=be start).
{ intros p z R;pose proof(lreach_reached _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D & B).
pose proof(Calls p f args A H s body ls rt r z Site (Inv s eq_refl D B) Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.QlY.preserves_lexical_phrase root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D & B).
pose proof(Leaves p On s o z Path (Live s eq_refl D B) Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(marked_lexical_invariant root start Q leaf mark callee Same Leaf Work Scope q t Check
(fun u MG D B=>locality start u MG D B Init) At Mark)as Finish.
exact(Finish t eq_refl (proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End Qapl.

Module QamX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Definition pair_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>
bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for"))
|_=>false end|_=>false end.
Example pair_local_scope:
forallb(excluded_entry pair_setter sender_member)(functions guestAst)=true /\
(keeps_local(strlit "written")after_set_for && nobind(strlit "written")after_set_for=true) /\
(keeps_local(strlit "set_for")after_set_for && nobind(strlit "set_for")after_set_for=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma pair_member_input {F}(s e:state 64 F)written second name tab:
authorization_tables s written second ->(tab=written \/tab=second) ->has_word s name tab ->
setter_row_input s e (Var Local name).
Proof.
intros(hp & a & b & Ptr & Al & Max & Gr) InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar & Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base & _ & _ & Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:apart_from(below_owns tab tab)(auth_row tab ar)).
{ intros d len c k (-> & ->) Seg;left;pose proof(proj1(instance_span s hp _ c k Ready Seg))as Low;
change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(apart_as_segments _ _)A tab (w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.

Definition local_pair_carry {F}(en:state 64 F):=forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second.

Theorem local_authorization_rows input ctxt s0 k en site s name key value e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deleg_body en ->recipient_key_below en ->local_pair_carry en ->
reached deleg_body en site s ->calls_here site(strlit "htab_set")[Var Local name;key;value] ->
sender_setter site=false ->recipient_setter site=false ->(name=strlit "written" \/name=strlit "set_for") ->
setter_row_input s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:pair_setter site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed & KW & KS).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(marked_delegation_lexical pair_setter en s site Closed C Visit M)as Lex.
destruct(reached_local_pair input ctxt s0 k en site s _ D Root Lex Here S R Keys)
as(gate & tab & second & P & Path & Order & Pair & First & Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(pair_member_input s e tab second _ tab Live (or_introl eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KW Path);exact First.
- apply(pair_member_input s e tab second _ second Live (or_intror eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KS Path);exact Second.
Qed.

Lemma pair_setter_name site x key value:
calls_here site(strlit "htab_set")[x;key;value] ->pair_setter site=true ->
exists name,x=Var Local name /\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> ->];destruct x;try discriminate;
match goal with |- context[Var ?sc _]=>destruct sc end;try discriminate;
cbn[pair_setter];intros P;apply andb_true_iff in P as(_ & N);apply orb_true_iff in N;
eexists;split;first [reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End QamX.

Module QaeH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qpl QN QT QJ Qaf QQ Qao Qab Qaa Qac Qat QbC Qa4 QeM Q5V QaG Qan Qae Qad Qhx Qby QQO QcS QaZ Qah QU QZ QaL Qak.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qoj Qbg QLi QpA Qbx Qa9 QaBT QlJ Qaq.
Import Qa7.
Lemma publisher_allocation_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "code")val(set_locals(locals s)z)in
lchild code_alloc s first_tail mid /\
evaluate(first_tail,mid)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M E Flow;unfold code_alloc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma publisher_copy_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(copy_tail,s)=(r,t) ->launch_flow r ->
exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\state_frame mid=state_frame z /\
evaluate(code_copy,s)=(None,mid) /\evaluate(publish_code,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(code_copy,s))as[o mid]eqn:C in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold code_copy in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.

Lemma header_byte_then {F}(s t:state 64 F) dst i n tail r:
mapped s ->has_word s code_key dst ->i<3 ->w2n dst+23<=dimword 64 ->
evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->launch_flow r ->
exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\
locals u=locals s /\globals u=globals s /\unchanged_around_bytes s u (w2n dst) 23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QLi.storebyte_no_return _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 0) (prefix_byte i n) eq_refl s u _ (proj1 M) B). }
subst o.
assert(Addr:eval s(code_addr i)=Some(ValWord(dst+n2w i)%w)).
{ unfold code_addr;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(increment_eval _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(byte_write_range (code_addr i) (Const(n2w n)) s u (dst+n2w i)%w (w2n dst) 23 Addr);[rewrite frame_slot_offset by lia;lia|exact B].
Qed.

Lemma publisher_copy_range {F}(s t:state 64 F) dst:
mapped s ->has_word s code_key dst ->w2n dst+23<=dimword 64 ->evaluate(code_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 23.
Proof.
intros M D Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(increment_eval s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite frame_slot_offset by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z (dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity) ltac:(lia) Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal (@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.

Theorem publisher_prefix {F}(s t:state 64 F) hp r:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists mid last,lreach code_alloc s publish_code mid /\has_word mid code_key hp /\
evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\unchanged_around_bytes s mid (w2n hp) 23.
Proof.
intros M H Max Eval Flow.
destruct(publisher_allocation_flow s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(alloc_call_frame s z _ b ls rt val (proj1 M) En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 24)));lia).
set(entry:=set_var code_key(ValWord hp)(set_locals(locals s)z))in *.
pose proof(lrs _ _ _ _ _ _ (lr0 _ _) Edge)as Lex.
pose proof(lreach_reached _ _ _ _ Lex)as Path.
change(reached code_alloc s first_tail entry)in Path.
assert(Dst:has_word entry code_key hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(header_byte_then entry last hp 0 239 second_tail r (path_mapped _ _ _ _ M Path) Dst ltac:(lia) Room Tail Flow)
as(u0 & B0 & R0 & L0 & G0 & F0).
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ B0))as P0.
assert(D0:has_word u0 code_key hp)by(unfold has_word;rewrite L0;exact Dst).
destruct(header_byte_then u0 last hp 1 1 third_tail r (path_mapped _ _ _ _ M P0) D0 ltac:(lia) Room R0 Flow)
as(u1 & B1 & R1 & L1 & G1 & F1).
pose proof(reached_child _ _ _ _ _ _ P0 (seq_right_run _ _ _ _ B1))as P1.
assert(D1:has_word u1 code_key hp)by(unfold has_word;rewrite L1;exact D0).
destruct(header_byte_then u1 last hp 2 0 copy_tail r (path_mapped _ _ _ _ M P1) D1 ltac:(lia) Room R1 Flow)
as(u2 & B2 & R2 & L2 & G2 & F2).
pose proof(reached_child _ _ _ _ _ _ P1 (seq_right_run _ _ _ _ B2))as P2.
assert(D2:has_word u2 code_key hp)by(unfold has_word;rewrite L2;exact D1).

pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(publisher_copy_flow u2 last r Mu R2 Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
pose proof(reached_child _ _ _ _ _ _ P2 (seq_right_run _ _ _ _ Copied))as Reached.
destruct(publisher_copy_range u2 mid hp Mu D2 Room Copied)as(L & G & Fcopy).
assert(Named:has_word mid code_key hp)by(unfold has_word;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ Lex (l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold heap_ptr_at;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.

Import QkK QdI Qep.
Theorem registered_publisher_prefix {F}(s t:state 64 F) r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists hp mid last,heap_ptr_at s hp /\lreach code_alloc s publish_code mid /\
has_word mid code_key hp /\evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\scan mid /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
unchanged_around_bytes s mid (w2n hp) 23 /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
destruct(publisher_prefix s t hp r M Ptr Cap E Out)as(mid & last & At & Dst & Tail & Frame & Top & Size & Names & Dom & Byte & Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size (conj Mem Names)))].
refine(registered_scan_message_field s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End QaeH.

Module QFF.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qa1G Qa1H Qakt QRc QPR Qfe.
Import Qbh Q7l Qbw QaKA QkL Qah QiM Qeh Qac.
Import Parameters SourceSemantics.
Import QaG Qa9H QagT QdI QkK Qep.

Import Qaif Qqr QjC Qh7.
Import Qan QVX Qoj Qbp QiO.
Import asm.
Import panLang.
Import Qa5 QMa Qajg Qnb Qaq Qe8 Qei QaA.
Import extra.
Import QxD QabA Qhx QcU.
Import Qbs Qbg QVw Qt8 Qbl.
Import QbsS.
Import QZa QbC QaY.
Local Opaque evaluate guest_table.
Definition authorizations_loop:prog 64:=match after_set_for with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))=>loop|_=>Skip end.
Definition te_read n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:after_set_for=
Dec(strlit "auths")One(te_read 144)(Dec(strlit "n")One(te_read 152)(Dec(strlit "i")One(Const(n2w 0))
(Seq authorizations_loop (panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque authorizations_loop.

Theorem authorization_loop_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End QFF.

Module QYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.
Import QuT Qa7.
Definition authorization_writer (f:funname):bool:=existsb (fun g=>bool_decide(f=g))
(List.map strlit ["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End QYH.

Module Qafh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QRS Qbt QeR Qag Qab QQ QG Qaf QJ Qan Qaa.
Open Scope N_scope.

Import QHC Qjv Qbl Qce QN QT QaY QbC Qa4 QdM Qbg Qao.
Local Opaque evaluate guest_table guestAst.


Import Qoj QFF.

Import Qbm QaeH QZ.
Definition insert_before_publication:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:sole_parent alloc_code_mark (Seq insert_before_publication code_alloc).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem publisher_identified {F}(start s:state 64 F) q:
code start=guest_table ->reached QG.entry_call start q s ->alloc_code_mark q=true ->q=code_alloc.
Proof.
intros C At Pass;destruct(recover_sole_parent _ _ _ _ _ publisher_parent C At Pass)as(u & Site & Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End Qafh.

Module QanR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY QuT Qag Qac QbC Qbg QbP.
Definition pair_leaf(q:prog 64):=alloc_code_mark q || pure_statement q.
Definition pair_callee f:=authorization_writer f || arithmetic_reader 8 f.



Lemma pair_same_data {F}(s t:state 64 F)written second:
w2n written<=w2n second ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_tables s written second ->authorization_tables t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp & a & b & H & A & Cap & _).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
exact(authorization_tables_frame s t written second hp hp Pair H Top A ltac:(lia) Dom Byte
(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.




Lemma pair_phrase_rules {F}(start en:state 64 F) root written second:
mapped start ->reached QG.entry_call start root en ->w2n written<=w2n second ->
let P:=fun t:state 64 F=>authorization_tables t written second in
(forall site f xs,authorization_writer f=true ->calls_here site f xs ->
preserves_lexical_invocation root en P site f xs) ->
(forall q,pair_leaf q=true ->ProofBatch0063.QlY.preserves_lexical_phrase root en P q) /\
(forall q f args,pair_callee f=true ->calls_here q f args ->preserves_lexical_invocation root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(lreach_reached _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+ pose proof(publisher_identified start x q (proj1 M)(reached_trans _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp & a & b & H & Al & Max & _).
destruct(publisher_prefix x t hp o Mx H Max Run Flow)as(mid & last & Sub & Name & Pub & End & Top & Size & _ & Dom & Byte & Mem).
assert(Lm:P mid).
{ apply(authorization_tables_frame x mid written second hp _ Live H Top (aligned_heap_next _ _) ltac:(lia) Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(mapped_lexical_check publish_code mid P(fun _=>false) authorization_writer
(path_mapped _ _ _ _ Mx(lreach_reached _ _ _ _ Sub))
(fun x y _=>pair_same_data x y written second ltac:(lia)) _ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;
exact(Writers p f args Write Call u body loc sh r v(join_lexical_paths _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(pair_same_data last t written second ltac:(lia)(f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Final).
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x t written second ltac:(lia)(arithmetic_read_only_sound no_reads no_reads_sound q Pure x t o (proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live (vs & Args & Look & _) Run _;pose proof(lreach_code _ _ _ _ (proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x z written second ltac:(lia)(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z r C Run)D B Live).
Qed.
End QanR.

Module Qan5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaaP Qaif QMa QabA Qajg Qoj Qbw QafA QVw QxD Qbl Qad Qae Qlu Qdy QG Qaa Qaf QJ Qan Qa7 Q8p QdS QU Qax Qbc Qc8 QxW QAl QQO QQ QN QT Qab Qav Qak.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qau QagX Qan4 Quf QZa.
Import Qcj QahH Qamh Qhx Qbj Qar Qam Qg7 QaX.

Import Qapl QamX QaeH QYH Qafh Qce Qjv QeR QlY Qag Qac QbC Qbg QbP.
Import Qbo QanR QmU Qns QvJ Qah Qcm QcU QZ Qb5 QP9 QuT.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qan5.

Module QZi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quf Qyi Qcr Qar Qbj QaX Qam Qhx QU QaA Qae Qad QxD QY QQ QJ QGR Qgf Qb2 Qbw Qa4 Qpy QOD Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QkB Qg4 QaH Qtk Qag Qac QjZ QN QJ Qjm Qeh Qaf.
Import lemmas.
Import QakZ QaQ Qbe Qa2 QaD QaJ QaS Qaw Qajs Qpy Qnb Qqr Qc8.

Import QRp QbR QcC QhN QaO Qcv Qan Qsb Qf2 QgR QaP Qc2 Qax Qbc QgY QlY Qa7 Qab Qaa QJ.

Example recovery_frontier_checks:
check_marks [] recovery_body=true /\ writes_other_heap recovery_body=true /\
excludes_site mem_init_mark after_memory_init recovery_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem recovery_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(recovery_body,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from recovery_body s 0).
{ apply(all_release_values_valid recovery_body s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer recovery_body s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post recovery_body s 0 C Base Rel (recovery_body,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.

Definition recovery_old_cells {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt out t hp,lreach root gate site u ->
QJ.entry_call u(strlit "recover_authority")xs b ls rt ->
authorization_tables u written second ->heap_ptr_at u hp ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.

Theorem recovery_pair_invocation {F} root(gate:state 64 F)site xs written second:
mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->
recovery_old_cells root gate site xs written second ->
preserves_lexical_invocation root gate(fun t=>authorization_tables t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(lreach_reached _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
change(b=recovery_body)in Id;subst b.
pose proof Pair as(hp & a & d & H & A & Cap & Group).
pose proof(proj1(proj1(proj1 Group _ (or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(authorization_tables_floor u written second hp Pair H)as Floor.
assert(Res:heap_resumes out)by(destruct out as[[| | | |v|tag err|event]|];cbn in *;tauto).
destruct(recovery_heap_frontier (set_locals ls(dec_clock u)) t hp out (proj1 Mu)
(eq_trans(path_base_address _ _ _ _ At)Base) H ltac:(lia) A Cap Run Res)as(top & Top & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(authorization_tables_frame u t written second hp top Pair H Top Al Size D B
(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End QZi.

Module Q52.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qhx QxD Qbw Qar Qbj Qcr QaX Qam QcU Qad Qae QZ.
Open Scope N_scope.

Import QRp Qabz QT QU QJ QeS QQ QG Qaf Qab QbI.

Definition with_authority (owns:word 64->N->Prop) (key b:word 64) n :=
owns b n \/ (b=key /\ n=24).




Theorem set_from_recovered_query {F}(s t:state 64 F) hp owns prefix row suffix key value ret:
instance_group s hp (with_authority owns key)(prefix++row::suffix) ->
List.NoDup(map table_address(prefix++row::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop (with_authority owns key)(prefix++replace_arrays row new::suffix) /\
forall b n a,other_segments (with_authority owns key)(prefix++suffix)b n ->
contained_word b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(set_group_member s t hp (with_authority owns key) prefix row suffix key value ret Group Unique).
- intros b n [Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite <-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End Q52.

Module QahI.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qhx QxD Qbw Qar Qbj Qcr QaX Qam QcU Qad Qae QZ.
Open Scope N_scope.

Import QRp Qabz QT QU QJ QeS QQ QG Qaf Qab QbI.

Import Q52 QeE Quf.


Theorem set_with_peer {F}(s t:state 64 F) hp owns row peer key value ret:
instance_group s hp owns[row;peer] ->table_address row<>table_address peer ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall b n,instance_segments row b n ->segment_apart key 24 b n) ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top owns[replace_arrays row a;peer] /\
forall b n c,other_segments owns [peer] b n ->contained_word b n c ->memory t c=memory s c.
Proof.
intros(Items & Apart) Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=other_segments owns [peer]).
destruct(Items row (or_introl eq_refl))as(R & Safe).
destruct(Items peer (or_intror(or_introl eq_refl)))as(P & PSafe).
assert(PeerFit:forall b n,instance_segments peer b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B & _ & S & Ct);exact(table_contents_segments _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(p & [<-|[]] & S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:instance_group s hp (with_authority Y key) [row]).
{ split;[|intros p q [<-|[]][<-|[]] N;contradiction].
intros p [<-|[]];split;[exact R|];intros b n c k [[O|(p & [<-|[]] & S)]|(-> & ->)] C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(set_from_recovered_query s t hp Y [] row [] key value ret Single
ltac:(constructor;[intros []|constructor]) YFit Low High Width Query Hp Al Cap M Tab K V Run)
as(top & a & Top & AlTop & Span & G & Keep).
assert(Frame:forall b n c,Y b n ->contained_word b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c (or_introl(or_introl O)) C). }
destruct(proj1 G _ (or_introl eq_refl))as(New & NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Pnew:instance_ready t top peer).
{ destruct P as(B & W & S & Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes peer) _ Ct(proj1 Span) W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj (or_introl eq_refl) Seg)|exact C]. }
assert(Cross:apart_from(instance_segments peer)(replace_arrays row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj (or_introl eq_refl) S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r [<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k (or_introl(or_introl O)) C).
- intros p q [<-|[<-|[]]][<-|[<-|[]]] Different;try contradiction;[exact Cross|exact(apart_instances _ _ Cross)].
Qed.

Lemma flip_pair {F}(s:state 64 F)hp owns a b:
instance_group s hp owns[a;b] ->instance_group s hp owns[b;a].
Proof. apply same_table_members;cbn;tauto. Qed.

Theorem set_selected_authorization {F}(s t:state 64 F) hp (X extra:word 64->N->Prop) written second a b tab key ret:
let kept:=fun base len=>X base len \/ extra base len in
instance_group s hp kept[auth_row written a;auth_row second b] ->
(forall p k,kept p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n hp) ->
written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp ->
(forall row,instance_ready s hp row ->table_address row=tab -> forall p k,instance_segments row p k ->segment_apart key 24 p k) ->
(forall c,query_words key 20 c ->contained_word key 24 c) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a1 b1,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top kept[auth_row written a1;auth_row second b1] /\
forall p k c,X p k ->contained_word p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne [->| ->] Low High Away Query H Al Cap M Tab K V Run.
- destruct(set_with_peer s t hp kept (auth_row written a)(auth_row second b)key (n2w 1)ret Gr Ne Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_introl eq_refl)))eq_refl) Query H Al Cap M Tab K V Run)as(top & a1 & T & A & Bound & Pair & Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
- destruct(set_with_peer s t hp kept (auth_row second b)(auth_row written a)key (n2w 1)ret (flip_pair _ _ _ _ _ Gr)
ltac:(change(second<>written);congruence) Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_intror(or_introl eq_refl))))eq_refl) Query H Al Cap M Tab K V Run)as(top & b1 & T & A & Bound & Pair & Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(flip_pair _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
Qed.
End QahI.
